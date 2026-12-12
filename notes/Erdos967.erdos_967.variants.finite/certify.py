"""
Rigorous-modulo-floating-point-bound certification that
    F(t) = sum_i c_i * n_i^(-i t)      (c_i, n_i given; n=1 is the constant term)
has no zero on [0, T].

Tier 1: numpy float64 on grid x_j = fl(j*h), j = 0..N+1 (N=ceil(T/h)).
        Certified at x_j if |F_num(x_j)| > M*r1 + E, r1 = h/2 + 4*ulp(T)  (r1 = covering radius).
        Lipschitz: |F'(t)| <= M = sum c_i ln n_i  (n_i>1, c_i>0).
Tier 2: flagged points: interval [x-r1, x+r1] covered by 1000 sub-points (numpy again, same E),
        sub-radius r2 = h1/2000... see code.
Tier 3: remaining sub-intervals: adaptive bisection with 50-digit mpmath, exact centres,
        criterion |F(c)| > M*w + E2 ; stop at width 1e-12 and report uncertifiable intervals.

ERROR BOUND E (floating-point error of the computed F at a double x, 0<=x<=T):
  For each term, phase a = x*L where L=fl(ln n):
    |L - ln n| <= 2^-53 * ln n                          -> phase error <= 2^-53 * ln n * T
    fl(x*L) rounding <= 2^-53 * |x L|  <= 2^-53*ln n*T  -> total phase error eps_n <= 2^-52 * ln n * T
  cos/sin of an exactly-given double argument: error <= ~2 ulp(1) ~ 4.5e-16 (numpy/libm, we allow 1e-15),
  coefficient c_i=fl(1/n) rel err 2^-53, sum of <=5 terms: rounding few*1e-16.
  Term error <= c_i*(eps_n + 1e-15);  hypot error ~1e-16.
  E_formula = sum_i c_i*(2^-52*ln n_i*T + 1e-15) + 1e-14.
  For T=1e7: E_formula ~ 1.2e-9;  T=1e8: ~1.2e-8.  The E actually used is 1e-7 (T<=1e7)
  or 1e-6 (T<=1e8), i.e. ~80x margin.  E_formula is printed and asserted <= E/10.
  Unverified assumption: numpy sin/cos have error O(1 ulp) for arguments up to 2e8 (checked
  empirically against 50 digits in sanity check (a), not proven).
"""
import sys, time, math, json, argparse
import numpy as np
from multiprocessing import Pool

import mpmath as mp
mp.mp.dps = 50

FUNCS = {
    # name: list of (c_num, c_den, n)   term = (c_num/c_den) * n^(-i t)
    'F':  [(1, 1, 1), (1, 2, 2), (1, 3, 3), (1, 5, 5)],
    'F2': [(1, 1, 1), (1, 2, 2), (1, 3, 3), (1, 8, 8), (1, 12, 12)],
    'G':  [(1, 2, 1), (1, 2, 2)],
}

NSUB = 1000
MIN_W = 5e-13        # half-width at which bisection stops (full width 1e-12)
E2 = mp.mpf('1e-30')

def setup(name):
    terms = FUNCS[name]
    c = np.array([a / b for a, b, n in terms])
    L = np.array([float(mp.log(n)) for a, b, n in terms])   # correctly rounded ln n
    return terms, c, L

def Mconst(terms):
    return sum(mp.mpf(a) / b * mp.log(n) for a, b, n in terms)

def Fnum(x, c, L):
    re = np.zeros_like(x); im = np.zeros_like(x)
    for ci, Li in zip(c, L):
        if Li == 0.0:
            re += ci
        else:
            ph = x * Li
            re += ci * np.cos(ph); im -= ci * np.sin(ph)
    return np.hypot(re, im)

def Fmp(t, terms):
    s = mp.mpc(0)
    for a, b, n in terms:
        s += mp.mpf(a) / b * mp.expjpi(-mp.mpf(t) * mp.log(n) / mp.pi)
    return s

# ---------------- worker -----------------
G = {}
def init(name, T, h, E):
    terms, c, L = setup(name)
    G.update(name=name, terms=terms, c=c, L=L, T=T, h=h, E=E, M=float(Mconst(terms)))
    G['ulp'] = float(np.spacing(T + 10.0))

def radii():
    h, ulp = G['h'], G['ulp']
    r1 = h / 2 + 4 * ulp
    h2 = h / NSUB
    r2 = h2 / 2 + 4 * ulp
    return r1, h2, r2

def work(args):
    j0, j1, margin = args          # points j0..j1 inclusive
    c, L, E, M, h = G['c'], G['L'], G['E'], G['M'], G['h']
    r1, h2, r2 = radii()
    j = np.arange(j0, j1 + 2, dtype=np.int64)          # one extra to check the gap
    xs = j.astype(np.float64) * h
    gap = float(np.max(np.diff(xs))) if len(xs) > 1 else h
    assert gap <= h + 4 * G['ulp'], ('grid gap too large', gap)
    x = xs[:-1]
    f = Fnum(x, c, L)
    thr1 = M * r1 + E + margin
    fl = np.nonzero(f <= thr1)[0]
    nflag = len(fl)
    K = min(200, len(f))
    idx = np.argpartition(f, K - 1)[:K]
    small = [(float(f[i]), float(x[i])) for i in idx]
    # tier 2
    failed = []
    nsub_eval = 0
    thr2 = M * r2 + E
    k = (np.arange(NSUB) + 0.5) * h2
    B = 2000
    for s in range(0, nflag, B):
        xf = x[fl[s:s + B]]
        y = (xf - h / 2)[:, None] + k[None, :]
        # tier-2 cover check: sub-interval k covers [y-r2,y+r2]; union covers [x-h/2-.., x+h/2+..] ⊇ [x-r1+4ulp.., ]
        # (r1 - h/2 = 4ulp is absorbed by the 4ulp inside r2 plus fl rounding of y, <= 1 ulp)
        f2 = Fnum(y, c, L)
        nsub_eval += y.size
        bad = np.nonzero(f2 <= thr2)
        for a, b in zip(*bad):
            failed.append(float(y[a, b]))
    return dict(n=len(x), nflag=nflag, small=small, failed=failed, nsub=nsub_eval,
                gap=gap, fmin=float(f.min()))

def tier3(args):
    ys, = args
    terms, M = G['terms'], mp.mpf(G['M'])
    M = Mconst(terms)
    r1, h2, r2 = radii()
    bad = []
    for y in ys:
        stack = [(mp.mpf(y), mp.mpf(r2))]
        while stack:
            cc, w = stack.pop()
            v = abs(Fmp(cc, terms))
            if v > M * w + E2:
                continue
            if w < MIN_W:
                bad.append((cc - w, cc + w, v, cc))
            else:
                stack.append((cc - w / 2, w / 2)); stack.append((cc + w / 2, w / 2))
    return [(str(a), str(b), str(v), str(c)) for a, b, v, c in bad]

def Eformula(terms, T):
    s = 1e-14
    for a, b, n in terms:
        s += (a / b) * (2.0 ** -52 * math.log(n) * T + 1e-15)
    return s

def local_min(t0, terms, width=0.02, it=120):
    lo, hi = mp.mpf(t0) - width, mp.mpf(t0) + width
    g = lambda t: abs(Fmp(t, terms))
    gr = (mp.sqrt(5) - 1) / 2
    a, b = lo, hi
    c1 = b - gr * (b - a); d1 = a + gr * (b - a)
    for _ in range(it):
        if g(c1) < g(d1): b = d1
        else: a = c1
        c1 = b - gr * (b - a); d1 = a + gr * (b - a)
    t = (a + b) / 2
    return t, g(t)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--func', default='F'); ap.add_argument('--T', type=float, default=1e7)
    ap.add_argument('--h', type=float, default=0.01); ap.add_argument('--E', type=float, default=1e-7)
    ap.add_argument('--chunk', type=int, default=2_000_000)
    ap.add_argument('--out', default='results.txt'); ap.add_argument('--procs', type=int, default=11)
    ap.add_argument('--sanity', action='store_true')
    a = ap.parse_args()
    name, T, h, E = a.func, a.T, a.h, a.E
    terms, c, L = setup(name)
    Ef = Eformula(terms, T)
    assert Ef <= E / 10, (Ef, E)
    margin = 1e-6
    N = int(math.ceil(T / h))
    t0 = time.time()
    lines = []
    def log(s):
        print(s, flush=True); lines.append(s)
    M = float(Mconst(terms))
    log(f"=== func={name} T={T!r} h={h!r} E={E!r} (E_formula={Ef:.3e}) M={M:.10f} margin={margin} N={N}")
    log("terms (c,n): " + str([(f'{p}/{q}', n) for p, q, n in terms]))
    chunks = [(j, min(j + a.chunk - 1, N + 1), margin) for j in range(0, N + 2, a.chunk)]
    # chunks cover j=0..N+1 (N+1 included so that T itself is covered)
    tot = nflag = nsub = 0; smalls = []; failed = []; maxgap = 0; fmin = 9
    with Pool(a.procs, initializer=init, initargs=(name, T, h, E)) as pool:
        for r in pool.imap_unordered(work, chunks):
            tot += r['n']; nflag += r['nflag']; nsub += r['nsub']; maxgap = max(maxgap, r['gap'])
            smalls += r['small']; failed += r['failed']; fmin = min(fmin, r['fmin'])
            smalls = sorted(smalls)[:2000]
        t1 = time.time()
        log(f"tier1 done: points={tot} flagged={nflag} tier2 subpoints={nsub} tier2-failed subintervals={len(failed)} "
            f"max grid gap={maxgap:.17g} (h={h}) min computed |F| on grid={fmin:.6e}  [{t1-t0:.1f}s]")
        # tier 3
        bad = []
        if failed:
            failed.sort()
            B = max(1, len(failed) // (a.procs * 8) + 1)
            batches = [(failed[i:i + B],) for i in range(0, len(failed), B)]
            for out in pool.imap_unordered(tier3, batches):
                bad += out
    badi = sorted([(mp.mpf(x), mp.mpf(y), mp.mpf(v), mp.mpf(cc)) for x, y, v, cc in bad], key=lambda z: z[0])
    # merge overlapping/adjacent
    merged = []
    for lo, hi, v, cc in badi:
        if merged and lo <= merged[-1][1] + mp.mpf('1e-11'):
            m = merged[-1]
            merged[-1] = [m[0], max(m[1], hi), min(m[2], v), m[3] if m[2] <= v else cc]
        else:
            merged.append([lo, hi, v, cc])
    log(f"tier3 done [{time.time()-t0:.1f}s]; uncertified bad leaf intervals={len(bad)}, merged uncertified regions={len(merged)}")
    for lo, hi, v, cc in merged[:60]:
        log(f"  UNCERTIFIED t in [{mp.nstr(lo,20)}, {mp.nstr(hi,20)}]  min|F(centre)|={mp.nstr(v,6)}")
    if len(merged) > 60: log(f"  ... {len(merged)-60} more")
    log("CERTIFIED (under stated E)" if not merged else "NOT CERTIFIED")
    # 20 smallest, distinct
    chosen = []
    for v, x in sorted(smalls):
        if all(abs(x - y) > 0.5 for _, y in chosen): chosen.append((v, x))
        if len(chosen) == 400: break
    rows = []
    for v, x in chosen:
        hp = abs(Fmp(x, terms))
        tm, vm = local_min(x, terms)
        rows.append((vm, tm, x, v, hp))
    rows.sort(key=lambda r: r[0])
    # dedupe refined minima (two grid candidates may refine to the same local min)
    uniq = []
    for r in rows:
        if all(abs(r[1] - u[1]) > 0.05 for u in uniq): uniq.append(r)
    log("20 smallest local minima of |F| among the 400 smallest distinct grid values (ranked by refined 50-digit local min; "
        "ternary search on +-0.02, non-rigorous). cols: grid t | numpy |F| at grid t | 50-digit |F| at grid t | refined t, |F|")
    for vm, tm, x, v, hp in uniq[:20]:
        log(f"  grid t={mp.nstr(mp.mpf(x),12)}  num={v:.6e}  hp={mp.nstr(hp,10)}  localmin t={mp.nstr(tm,14)} |F|={mp.nstr(vm,10)}")
    best = (uniq[0][1], uniq[0][0])
    log(f"global minimum found (refined, non-rigorous local search): t={mp.nstr(best[0],14)} |F|={mp.nstr(best[1],10)}")
    log(f"total run time {time.time()-t0:.1f}s")
    if a.sanity and name != 'G':
        rng = np.random.default_rng(12345)
        ts = rng.uniform(0, T, 1000)
        fn = Fnum(ts, c, L)
        md = max(abs(fn[i] - abs(Fmp(float(ts[i]), terms))) for i in range(1000))
        log(f"SANITY (a): max |numpy |F| - 50-digit |F|| over 1000 random t in [0,T] = {float(md):.3e}  (E={E}) -> {'OK' if md < E else 'FAIL'}")
        # also complex-value discrepancy not needed: |F| enters the criterion.
    with open(a.out, 'a', encoding='utf8') as fh:
        fh.write("\n".join(lines) + "\n\n")

if __name__ == '__main__':
    main()

"""Two-sided collision search for a counterexample to:
   for distinct primes p, q and real t != 0, p^(it) and q^(it) are not both algebraic.

Candidates: alpha = z / conj(z) with z a primitive integer of an imaginary quadratic field
Q(sqrt(-d)), norm(z) <= X.  (Every element of modulus 1 of the field is of this form.)
For p:  t = (arg(alpha) + 2 pi m) / log p,   |t| <= T.
For q:  t = (arg(beta)  + 2 pi n) / log q,   |t| <= T.
A counterexample inside the family is an exact coincidence of a p-value and a q-value.
We list near coincidences, compare their number with the uniform-random prediction, and
recompute the closest ones with 60 digits.
"""
import sys, math
import numpy as np
import mpmath as mp

FIELDS = [1, 2, 3, 5, 6, 7, 10, 11, 13, 15, 19, 23]
X = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
T = float(sys.argv[2]) if len(sys.argv) > 2 else 200.0
PAIRS = [(2, 3), (2, 5), (3, 5)]


def candidates():
    """returns arrays d, x, y, theta (float) of all alpha = z/conj z, deduplicated by theta."""
    D, Xs, Ys, TH = [], [], [], []
    for d in FIELDS:
        half = (d % 4 == 3)
        ymax = int(math.sqrt(X / ((d / 4.0) if half else d))) + 1
        for y in range(1, ymax + 1):
            if half:
                # z = x + y(1+sqrt(-d))/2 ; norm = x^2 + x y + (d+1)/4 y^2
                c = (d + 1) // 4 * y * y
                disc = y * y - 4 * (c - X)
                if disc < 0:
                    continue
                r = math.sqrt(disc)
                lo, hi = int(math.floor((-y - r) / 2)) - 1, int(math.ceil((-y + r) / 2)) + 1
            else:
                rem = X - d * y * y
                if rem < 0:
                    continue
                r = int(math.isqrt(rem))
                lo, hi = -r, r
            xs = np.arange(lo, hi + 1, dtype=np.int64)
            if half:
                nrm = xs * xs + xs * y + c
            else:
                nrm = xs * xs + d * y * y
            xs = xs[(nrm <= X) & (np.gcd(xs, y) == 1)]
            if xs.size == 0:
                continue
            re = xs + (y / 2.0 if half else 0.0)
            im = (y * math.sqrt(d) / 2.0) if half else (y * math.sqrt(d))
            th = 2.0 * np.arctan2(im, re)
            th = (th + np.pi) % (2 * np.pi) - np.pi
            D.append(np.full(xs.size, d)); Xs.append(xs); Ys.append(np.full(xs.size, y)); TH.append(th)
    D = np.concatenate(D); Xs = np.concatenate(Xs); Ys = np.concatenate(Ys); TH = np.concatenate(TH)
    # deduplicate equal theta (same alpha reached from two fields can only be a root of unity)
    order = np.argsort(TH)
    D, Xs, Ys, TH = D[order], Xs[order], Ys[order], TH[order]
    keep = np.ones(TH.size, dtype=bool)
    keep[1:] = np.diff(TH) > 1e-13
    return D[keep], Xs[keep], Ys[keep], TH[keep]


def tlist(TH, p):
    lp = math.log(p)
    M = int(T * lp / (2 * math.pi)) + 2
    ts, idx, ms = [], [], []
    base = np.arange(TH.size)
    for m in range(-M, M + 1):
        t = (TH + 2 * math.pi * m) / lp
        ok = (np.abs(t) <= T) & (np.abs(t) > 1e-9)
        ts.append(t[ok]); idx.append(base[ok]); ms.append(np.full(int(ok.sum()), m))
    return np.concatenate(ts), np.concatenate(idx), np.concatenate(ms)


def exact_t(d, x, y, m, p):
    mp.mp.dps = 60
    half = (d % 4 == 3)
    re = mp.mpf(int(x)) + (mp.mpf(int(y)) / 2 if half else 0)
    im = (mp.mpf(int(y)) * mp.sqrt(d) / 2) if half else (mp.mpf(int(y)) * mp.sqrt(d))
    th = 2 * mp.atan2(im, re)
    # wrap to (-pi, pi]
    th = th - 2 * mp.pi * mp.floor((th + mp.pi) / (2 * mp.pi))
    return (th + 2 * mp.pi * int(m)) / mp.log(p)


def main():
    D, Xs, Ys, TH = candidates()
    print("fields d =", FIELDS, " norm bound X =", X, " |t| <=", T)
    print("number of candidates alpha (distinct):", TH.size, flush=True)
    for p, q in PAIRS:
        tp, ip, mpm = tlist(TH, p)
        tq, iq, mq = tlist(TH, q)
        o = np.argsort(tq); tq, iq, mq = tq[o], iq[o], mq[o]
        pos = np.searchsorted(tq, tp)
        best = np.full(tp.size, np.inf); arg = np.zeros(tp.size, dtype=np.int64)
        for sh in (-1, 0):
            j = np.clip(pos + sh, 0, tq.size - 1)
            g = np.abs(tq[j] - tp)
            upd = g < best
            best[upd] = g[upd]; arg[upd] = j[upd]
        N1, N2 = tp.size, tq.size
        print("\npair p=%d q=%d : %d values on the p side, %d on the q side" % (p, q, N1, N2))
        print("  near coincidences |t_p - t_q| < delta : observed / expected if random (N1*N2*delta/T)")
        for delta in (1e-6, 1e-7, 1e-8, 1e-9, 1e-10):
            obs = int((best < delta).sum()); exp = N1 * N2 * delta / T
            print("    delta=%.0e : %8d / %10.1f   ratio %.3f" % (delta, obs, exp, obs / exp if exp > 0 else float('nan')))
        k = np.argsort(best)[:8]
        print("  closest 8, recomputed with 60 digits (gap must be nonzero):")
        for i in k:
            j = arg[i]
            a = exact_t(D[ip[i]], Xs[ip[i]], Ys[ip[i]], mpm[i], p)
            b = exact_t(D[iq[j]], Xs[iq[j]], Ys[iq[j]], mq[j], q)
            print("    t=%s  gap=%s   alpha: d=%d z=(%d,%d) m=%d ; beta: d=%d z=(%d,%d) n=%d" % (
                mp.nstr(a, 15), mp.nstr(abs(a - b), 6),
                D[ip[i]], Xs[ip[i]], Ys[ip[i]], mpm[i], D[iq[j]], Xs[iq[j]], Ys[iq[j]], mq[j]))
        print("  expected smallest gap if random: about %.2e" % (T / (N1 * N2)), flush=True)


main()

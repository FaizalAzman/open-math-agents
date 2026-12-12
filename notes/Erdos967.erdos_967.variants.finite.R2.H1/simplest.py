"""Simplest instance of the step: p^(it) = 1, i.e. t = 2 pi / log p.  Then q^(it) = w with
   w = exp(2 pi i log q / log p),   and the step says w is transcendental.
w has modulus 1, so w is algebraic iff c = Re w = cos(2 pi log q / log p) is algebraic.
Test: integer relation search (PSLQ) for a polynomial of degree <= DEG with integer coefficients
of absolute value <= MAXC vanishing at c.  Controls: cos(2 pi/7), cos(2 pi/11) must be found;
cos(1) must not.
"""
import sys, time
import mpmath as mp

DEG = int(sys.argv[1]) if len(sys.argv) > 1 else 12
MAXC = int(sys.argv[2]) if len(sys.argv) > 2 else 10**6
DPS = int(sys.argv[3]) if len(sys.argv) > 3 else 250
mp.mp.dps = DPS


def test(name, c):
    t0 = time.time()
    vec = [mp.mpf(1)] + [c ** k for k in range(1, DEG + 1)]
    try:
        rel = mp.pslq(vec, maxcoeff=MAXC, maxsteps=10**6)
    except Exception as e:
        rel = None
        name += " [pslq exception %r]" % (e,)
    if rel is None:
        print("%-34s no relation (degree <= %d, |coeff| <= %d)   %.1fs" % (name, DEG, MAXC, time.time() - t0), flush=True)
    else:
        mp.mp.dps = 2 * DPS
        c2 = eval_c[name]() if name in eval_c else c
        val = sum(r * c2 ** k for k, r in enumerate(rel))
        mp.mp.dps = DPS
        print("%-34s RELATION %s   |poly(c)| at %d digits = %s   %.1fs" % (
            name, rel, 2 * DPS, mp.nstr(abs(val), 5), time.time() - t0), flush=True)


eval_c = {}
def reg(name, f):
    eval_c[name] = f
    return name, f()

print("settings: degree <= %d, |coeff| <= %d, %d digits" % (DEG, MAXC, DPS), flush=True)
for name, c in [reg("control cos(2pi/7)", lambda: mp.cos(2 * mp.pi / 7)),
                reg("control cos(2pi/11)", lambda: mp.cos(2 * mp.pi / 11)),
                reg("control cos(1)", lambda: mp.cos(1))]:
    test(name, c)
for p, q in [(2, 3), (3, 2), (2, 5), (5, 2), (3, 5), (5, 3), (2, 7), (7, 2), (3, 7), (7, 3)]:
    nm, c = reg("cos(2 pi log %d / log %d)" % (q, p), (lambda p=p, q=q: mp.cos(2 * mp.pi * mp.log(q) / mp.log(p))))
    test(nm, c)

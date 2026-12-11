"""Exact arithmetic checks for delay-one saturated profiles, exterior bounds, and connected three-maxima caps."""
import gzip
import json
import os
import runpy
from fractions import Fraction as F
from itertools import permutations
from math import comb


def need(test, message):
    if not test:
        raise ArithmeticError(message)


def two_heads():
    def last_bound(x):
        return (F(2, 3) - x) * (1 + (F(4, 3) + x) * x - (5 - 9*x) / 35)

    xmax = F(25, 108)
    gaps = [last_bound(x) - F(5, 9) for x in (F(0), xmax)]
    need(gaps == [F(1, 63), F(1259, 1259712)], "last cubic endpoints")
    need((5 - 9*xmax)/35 == F(1, 12), "extremal cross term")
    # Check the deletion-of-both-heads disintegration on an asymmetric
    # poset with a shared gate, using independent full extension counts.
    names = ('A', 'B', 'i', 'j', 'y', 't', 'g')
    pred = {'A': (), 'B': (), 'i': ('A',), 'j': ('A',), 'y': ('B',),
            't': ('A', 'B', 'i'), 'g': ('i', 'j')}
    def words(letters):
        for w in permutations(letters):
            where = dict(zip(w, range(len(w))))
            if all(where[x] < where[v] for v in w for x in pred[v] if x in where):
                yield w
    raw = {}
    for w in words(names):
        tau = tuple(v for v in w if v not in ('A', 'B'))
        weight = 4 if w[1] in ('A', 'B') else 3
        row = raw.setdefault(tau, [0, 0, 0])
        row[0] += weight
        row[1] += weight * (w.index('i') < w.index('B'))
        row[2] += weight * (w.index('j') < w.index('i'))
    for tau in words(names[2:]):
        def run(pool):
            return next((k for k, v in enumerate(tau) if v not in pool), len(tau))
        la, lb, h = run(('i', 'j', 'g')), run(('y',)), run(('j',))
        total = 8 + 3*(la + lb)
        need(raw[tau] == [total, 3*(la-h), total*(tau.index('j') < tau.index('i'))],
             "wordwise insertion weights")
    print("m=2 k=2 cubic endpoint gaps", *gaps)


def certificate_margin():
    here = os.path.dirname(os.path.abspath(__file__))
    old = runpy.run_path(os.path.join(here, 'verify_delayone_m3_k1.py'))
    with gzip.open(os.path.join(here, 'certs_delayone', 'cert_m3_k1.json.gz'), 'rt', encoding='utf-8') as book:
        data = json.load(book)
    best = F(1, 25)
    counts = []
    for first in ('before', 'after'):
        for second in ('before', 'after'):
            count = 0
            stack = [(data['branches'][first + '_' + second], [F(0)]*7, [F(1)]*7)]
            while stack:
                node, lo, hi = stack.pop()
                if node['leaf']:
                    cert = node['cert']
                    bound = old['verify_leaf'](lo, hi, first, second, cert)
                    mass = sum(F(num, den) for _, num, den in cert['y'])
                    need(mass > 0 and bound < 0, "nonseparating leaf")
                    best = min(best, -bound/(34*mass))
                    count += 1
                else:
                    i, cut = node['split'], F(*node['mid'])
                    need(0 <= i < 7 and lo[i] < cut < hi[i], "invalid certificate split")
                    upper, lower = hi.copy(), lo.copy()
                    upper[i], lower[i] = cut, cut
                    stack.extend(((node['left'], lo, upper), (node['right'], lower, hi)))
            counts.append(count)
    need(counts == [35, 34, 9, 68] and old['negative_test'](data), "certificate coverage")
    print("m=3 k=1 certified excess-run radius", best, "leaves", counts)
    return best


def exterior():
    lower, upper, d = F(3332, 10000), F(3334, 10000), F(833, 5000)
    need(lower**2/(1-lower) < d and upper == F(1, 2)-d, "interval for r")
    missing = upper**2/(1-upper) - d
    rho = lower*d/(lower+d)
    b = 1 + 2*lower
    c = 1 + 3*lower
    for j in range(2, 9):
        term = max(F(0), lower**j - missing)
        b += (j+1)*term
        c += comb(j+2, 2)*term
    b0, c0 = F(224, 100), F(331, 100)
    ceiling = (1+upper-2*d)/(3*rho) - 2
    need(b > b0 and c > c0 and ceiling < F(1002, 1000), "moment bounds")
    prod = F(0)
    for t0 in (F(273, 1000), F(282, 1000), F(286, 1000), F(288, 1000)):
        need((1-upper-t0)*(1+t0+2*prod) > F(1, 2), "sum lower bound")
        top = (F(1, 2) - c0*prod)/b0
        need(t0/2 <= top <= t0, "product interval")
        new = top*(t0-top)
        prod = F((100000*new).__floor__(), 100000)
    need(3*t0 + 8*prod > ceiling, "exterior tail contradiction")
    # A rational enclosure of the scalar extremizer for rho_2.
    rl, ru = F(36602, 100000), F(36603, 100000)
    need(rl + rl**2 < F(1, 2) < ru + ru**2, "quadratic extremizer")
    s2, s3 = F(23, 100), F(1, 1000)
    s = (1-rl-s2-s3, s2, s3)
    b, c = 1+2*ru+3*ru**2, 1+3*ru+6*ru**2
    den = 1+rl+rl**2
    for j in range(3):
        i, k = [v for v in range(3) if v != j]
        need(3*s[j]*(1+s[i]+s[k]+2*s[i]*s[k]) < den, "limiting first row")
        for i in range(j):
            k = 3-i-j
            need(3*s[j]*(b+c*s[k]) < den, "limiting second row")
    need(3*ru**2*(3+3*(s2+s3)+8*s2*s3) < den, "limiting exterior row")
    zl, zu = F(3, 25), F(121, 1000)
    cubic = lambda z: 6*z**3+21*z**2+14*z-2
    need(cubic(zl) < 0 < cubic(zu) and zu < (F(1, 2)-zu)**2, "B2 extremizer")
    later = 1/(2*(2+zu))
    need(F(1, 2)+zu-later < F(39, 100) and 1/(2*(2+zl)) < F(24, 100)
         and F(39, 100)*(1+F(24, 100)) < F(1, 2)
         and zu*(3+3*F(24, 100)) < F(1, 2), "B2 nonbinding rows")
    print("exterior tail <", d, "last lower product", prod)


def front_of_exterior():
    third, stop, split = F(1, 3), F(7, 18), F(11, 30)
    target = lambda r: F(3, 2)+9*r
    need(45*(F(1, 2)-stop) == target(stop), "upper r endpoint")
    need((45-F(27, 6))*third**2 == target(third), "lower r endpoint")
    for r in (F(0), split):
        need((18+27*(r+F(1, 4)))*r**2 < target(r), "small head mass")
        need(F(63, 2)*r**2 < target(r), "rho equals r squared")
    need(split**2 > F(1, 2)-split, "split at upper envelope")
    for s in (F(1, 4), F(1, 2)):
        for r in (third, stop):
            z = target(r)/45
            need(0 < r*r+r*s-z and (r*r+r*s-z)**2 < s*z, "lower rho endpoint")
        for r in (F(9, 25), stop):
            z = F(1, 2)-r
            need(0 < r*r+r*s-z and 18*z+27*(r*r+r*s-z)**2/s < target(r),
                 "upper rho endpoint")
    # Larger singleton ideals: all later head masses are at most V.
    v, r0 = F(11, 40), F(117, 400)
    need((1+r0)/(3*(1+2*r0)) < v, "head mass cap")
    for r in (r0, third):
        for s in (r, 1-r):
            t = 1-r-s
            need(3*s*(1+t+2*v*(t-v)) > 1+r, "earliest head vs marked mass")
    J = F(517, 351)
    need(F(5, 12)*(4-F(5, 12)) > J and F(3, 8)*(4-F(3, 8)+third) > J,
         "later-head inversion thresholds")
    def quadratic(v):
        return F(12, 11)+(4+F(72, 11))*v-13*v*v
    need(quadratic(F(3, 11)) == 3 and quadratic(F(5, 12)) == F(5113, 1584) > 3,
         "first head lower bound")
    need(1/(2+2*F(1, 8)*F(7, 8)) == F(32, 71) < F(5, 11), "private point in ideal")
    need(1-F(100, 199)-F(5, 12) > F(2, 25)
         and F(3, 8)*(4-F(3, 8)+F(8, 25)) > J
         and F(5, 8)-F(100, 199) > F(61, 500)
         and F(199, 100)+2*F(61, 500)*(F(99, 100)-F(61, 500)) > F(11, 5),
         "first private hazard outside the ideal")
    print("B1 private letter and arbitrary-ideal head bounds PASS")


def cap_bounds():
    for n, r in [(135, F(0)), (105, F(117, 400))]:
        a = F(1, 2)
        h = F(1, 3) + 1/(2*(n-2)*(1+r))
        t = h/(1+a)
        need((1-a-t)*(1+t) >= h, "three-maxima threshold")
    gap = (23*F(3, 16)-17*F(3, 16)**2-3)/12
    need(gap == F(183, 3072), "arbitrary-ideal reverse root upper margin")
    need(F(1, 2)-F(4, 55) > F(1, 3)+F(1, 11), "skewed maxima margin")
    # Coefficients for optional third-head insertions before a given target.
    for need_w in (True, False):
        legal = [p for p in permutations('waz') if p.index('a') < p.index('z')
                 and (not need_w or p.index('w') < p.index('z'))]
        base = sum(1+(p[0]=='w') for p in legal)
        extra = sum(1+((p[:i]+('h',)+p[i:])[0]=='w') for p in legal for i in range(4))
        need((base, extra) == ((3, 11) if need_w else (4, 15)), "private mixed prefixes")
    print("reverse-cap margins and mixed prefixes PASS")


if __name__ == '__main__':
    two_heads()
    need(certificate_margin() == F(857, 1631998368), "changed excess-run radius")
    exterior()
    front_of_exterior()
    cap_bounds()
    runpy.run_path(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'verify_delayone_analytic_1.py'))['check_fork']()
    print("PASS")

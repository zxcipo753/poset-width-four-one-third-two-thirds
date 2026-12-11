"""Exact necessary-condition search and Farkas replay. Run from the report directory."""
import argparse
import gzip
import json
import os
import runpy
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

_HERE = os.path.dirname(os.path.abspath(__file__))
base = runpy.run_path(os.path.join(_HERE, 'verify_delayone_boxes_base.py'))
OldCore = base['Core']
linear, plus, unit = (base[k] for k in ('linear', 'plus', 'unit'))
check, value = base['check'], base['value']
ZERO, ONE, CONST = F(0), F(1), -1
FORMAT = 'prong-a-pass3-v1'
IDEALS = ('ideal','ideal-2','ideal-3','ideal-12','ideal-13','ideal-23')
AMBIENT = IDEALS + ('b1-free','b1-gated')


def path_mask(path):
    return sum(path)


def rate(limits, start, path):
    result = ONE
    for a in path:
        result *= limits[start, a][0]
        start |= a
    return result


def cyclic(core, choices):
    # Poset arrows and strict majority arrows point in the same direction.
    above = {a: 0 for a in core.bits.values()}
    for v, pred in core.prereq.items():
        for u in above:
            if pred & u:
                above[u] |= v
    for loser, winner in core.fixed + choices:
        above[winner] |= loser
    for v in above:
        for u in above:
            if above[u] & v:
                above[u] |= above[v]
    return any(u & later for u, later in above.items())


def deletion_planes(core, limits):
    q = core.q
    rows = []
    for s, available in core.avail.items():
        for a, b in combinations(available, 2):
            for index in (0, 1):
                x, y = limits[s, a][index], limits[s, b][index]
                rows.append(linear((y, q(s|a)), (x, q(s|b)), (-x*y, q(s)), (-1, q(s|a|b))))
        for a in available:
            lo, hi = limits[s, a]
            for b in core.avail[s|a]:
                if b not in available:
                    rows.append(linear((1, q(s|a|b)), (-(lo+hi), q(s|a)), (lo*hi, q(s))))
    return rows


class Core(OldCore):
    """The head-only rows, followed by the two deletion bounds."""
    def rows(self, bounds, choices, audit=None):
        if audit is None and cyclic(self, choices):
            return [unit(CONST)]
        rows = super().rows(bounds, choices, audit)
        limits = self.tighten(bounds)
        if limits is None:
            return rows
        rows.extend(deletion_planes(self, limits))
        if self.m != 3:
            return rows
        bit, q = self.bits, self.q
        A, B, C, z, v = (bit[k] for k in ('u1', 'u2', 'u3', 'z1', 'z2'))
        heads = A | B | C
        targets = set(self.fixed + choices)

        def add(pair, num):
            if pair in targets:
                if audit is not None:
                    audit(*pair, num)
                rows.append(linear((3, num), (-1, self.Z)))

        races = [((v, z), [(v,)])]
        if 'x2' in bit:
            x = bit['x2']
            races.extend([((x, v), [(z, x)]), ((v, x), [(v,), (z, v)])])

        for pair, paths in races:
            xrate = sum(rate(limits, A, path) for path in paths)
            tail = linear((1, q(0)), (-1, q(A)), (-1, q(A|B)), (-1, q(A|C)))
            allterms = [(11*xrate, tail)]
            for path in paths:
                mask = path_mask(path)
                allterms.extend([(3, q(A|mask)), (8, q(A|B|mask)),
                                 (8, q(A|C|mask)), (8, q(heads|mask))])
            add(pair, linear(*allterms))
            add(pair, linear((11*xrate,q(0)),(-8*xrate,q(A)),(-3*xrate,q(A|B)),
                             (-3*xrate,q(A|C)),(8*xrate,q(heads))))
            for j, h in ((B, C), (C, B)):
                tj = A | j
                vrate = sum(rate(limits, tj, path) for path in paths)
                terms = [(11*vrate, q(j)), (-3*vrate, q(tj)),
                         (3*xrate, linear((1, q(h)), (-1, q(h|A))))]
                for path in paths:
                    mask = path_mask(path)
                    terms.extend([(3, q(A|mask)), (3*(len(path)-1), q(tj|mask)),
                                  (2, q(heads|mask)), (4, q(h|A|mask))])
                add(pair, linear(*terms))

        for j, h in ((B, C), (C, B)):
            tj = A | j
            ah = linear((1,q(h)),(-1,q(h|A)),(-1,q(h|j)))
            for target, other in ((z, v), (v, z)):
                l = limits[A,target][0]
                terms = [(3,q(A|target)),(3*l*limits[0,A][0],ah)]
                for initial, weight in ((other,3),(h,8)):
                    start = A|initial
                    leftover = linear((1,q(start)),(-1,q(start|target)),(-1,q(start|j)))
                    terms.extend([(weight,q(start|target)),(weight*l,leftover)])
                add((target,j),linear(*terms))
                upper = limits[tj, h][1] + limits[tj, other][1]
                if upper >= 1:
                    continue
                inv = ONE/(1-upper)
                paths = [(target, (target,), inv)]
                if target == z and 'x2' in bit:
                    later = limits[tj|z, h][1] + limits[tj|z, other][1]
                    if later < 1:
                        paths.append((bit['x2'], (z, bit['x2']), inv + ONE/(1-later)))
                for end, path, cost in paths:
                    # h first, followed by A; or a one-head exit at h, then A and path.
                    xr = rate(limits, A, path)
                    add((end, j), linear((3, q(A)), (-3*cost, q(tj)),
                                         (4, q(h|A|path_mask(path))),
                                         (3*limits[0, A][0]*xr, ah)))
        return rows


class Ambient:
    """Uniform full P. The marks form an ideal in both structural models."""
    tighten = OldCore.tighten
    initial = OldCore.initial
    q = OldCore.q

    def __init__(self, profile):
        self.profile = profile
        exterior = profile.startswith('b1-')
        pred = {'b': (), 'w1': (), 'u1': ('b',), 'u2': ('b',), 'u3': ('b',)}
        if exterior:
            pred['w2'] = ('w1',)
            pred['x'] = ('u1', 'w1') if profile == 'b1-gated' else ('u1',)
        else:
            check(profile in IDEALS, 'unknown ambient profile')
            pred['z'] = ('u1', 'w1')
            if profile != 'ideal':
                pred['y'] = tuple('u'+i for i in profile.split('-')[1])
        self.names = list(pred)
        self.bits = bit = {a: 1 << i for i, a in enumerate(pred)}
        self.prereq = {}
        for a, parents in pred.items():
            needed = 0
            for parent in parents:
                needed |= bit[parent] | self.prereq[bit[parent]]
            self.prereq[bit[a]] = needed
        self.ideals = [s for s in range(1+sum(bit.values()))
                       if all(not (s & a) or not (p & ~s) for a, p in self.prereq.items())]
        self.index = {s: i for i, s in enumerate(self.ideals)}
        self.avail = {s: tuple(a for a, p in self.prereq.items() if not (a & s or p & ~s))
                      for s in self.ideals}
        self.edges = [(s, a) for s in self.ideals for a in self.avail[s]]
        self.order_bounds = []
        for s, a in self.edges:
            for v in self.avail[s|a]:
                if v in self.avail[s]:
                    self.order_bounds.append(((s, v), (s|a, v)))
                else:
                    self.order_bounds.append(((s|a, v), (s, a)))

        b, w, A = bit['b'], bit['w1'], bit['u1']
        self.complete = {0, b, w, b|w, b|A, b|w|A}
        if exterior:
            # After b,w1,u1 the four parked-chain choices include x.
            # After b,u1, a gated x is still unavailable.
            majority = ['b', 'w1', 'u1', 'w2', 'u2', 'u3']
        else:
            # After b,u1 only w1 and the two later heads can appear.
            majority = ['b', 'w1', 'u1', 'u2', 'u3']
        self.complete.update(s for s in self.ideals if len(self.avail[s]) == 4)
        self.fixed = [(bit[v], bit[u]) for u, v in combinations(majority, 2)
                      if not self.prereq[bit[v]] & bit[u]]
        if exterior and profile == 'b1-free':
            self.fixed.append((bit['x'], w))  # transitivity through u1
        self.pairs = [(u, v) for u, v in combinations(bit.values(), 2)
                      if not (self.prereq[u] & v or self.prereq[v] & u)
                      and (u, v) not in self.fixed and (v, u) not in self.fixed]
        self.stop = {s: linear((1, self.q(s)), *((-1, self.q(s|v)) for v in avail))
                     for s, avail in self.avail.items()}

    def race(self, limits, winners, losers):
        """Lower bound for the first of winners | losers belonging to winners."""
        @lru_cache(None)
        def projected(s):
            rates = []
            for v in self.avail[s]:
                outcome = ONE if v & winners else ZERO if v & losers else projected(s|v)
                rates.append((limits[s, v][0], outcome))
            floor = min(outcome for _, outcome in rates)
            return floor + sum(p*(outcome-floor) for p, outcome in rates)

        @lru_cache(None)
        def prefix(s):
            terms = [] if s in self.complete else [(projected(s), self.stop[s])]
            for v in self.avail[s]:
                if v & winners:
                    terms.append((1, self.q(s|v)))
                elif not v & losers:
                    terms.append((1, prefix(s|v)))
            return linear(*terms)
        return prefix(0)

    def rows(self, bounds, choices, audit=None):
        if audit is None and cyclic(self, choices):
            return [unit(CONST)]
        limits = self.tighten(bounds)
        if limits is None:
            return [unit(CONST)]
        q, bit = self.q, self.bits
        rows = []
        def le(*terms):
            rows.append(linear(*terms))
        def eq(row):
            le((1, row))
            le((-1, row))
        eq(linear((1, q(0)), (-1, unit(CONST))))
        rows.extend(deletion_planes(self, limits))
        for s in self.ideals:
            if s in self.complete:
                eq(self.stop[s])
            else:
                le((-1, self.stop[s]))
            for v in self.avail[s]:
                lo, hi = limits[s, v]
                le((lo, q(s)), (-1, q(s|v)))
                le((1, q(s|v)), (-hi, q(s)))

        for a, b in self.fixed + choices:
            num = self.race(limits, a, b)
            if audit is not None:
                audit(a, b, num)
            le((3, num), (-1, q(0)))
        b, w, A, B, C = (bit[k] for k in ('b', 'w1', 'u1', 'u2', 'u3'))
        bw = b | w
        # q(bw)/q(b) is the exterior first probability in Q.
        le((F(117, 400), q(b)), (-1, q(bw)))
        if self.profile in IDEALS:
            le((F(5, 11), q(bw)), (-1, q(bw|A)))
            le((1, q(bw|A)), (-F(4, 5), q(bw)))
            le((F(1, 100), q(bw|A)), (-1, q(bw|A|bit['z'])))
            le((1, q(b|A)), (-1, q(bw)))  # s1 < r
            # Extra prefix mass in ambient units and the head-only u1:w slack.
            heads = A|B|C
            cij = q(bw|heads)
            pairs = [q(bw|i|j) for i, j in combinations((A, B, C), 2)]
            base_z = linear((3, q(bw)), *((2, row) for row in pairs), (6, cij))
            delta = linear((1, q(0)), (-1, base_z))
            long_run = linear((6,q(b|heads)),(-6,cij))
            short_run = linear((1,delta),(-1,long_run))
            p_low = max(F(5, 11), limits[bw, A][0])
            z = bit['z']
            targets = set(self.fixed+choices)
            radius = F(18601, 2131200)
            short_radius = F(857,2172192)
            if (z, B) in targets and (z, C) in targets:
                radius = F(179857, 9831168)
                short_radius = F(179857,16293888)
            if (z, B) in targets and (C, z) in targets:
                radius = F(3955, 170496)
                short_radius = radius
            le((radius, q(bw)), (-1, delta))
            le((short_radius, q(bw)), (-1, short_run))
            le((1,long_run),(-6*F(283,117),cij))
            xl, xu = limits[bw|A, z]
            quad = min(xl*(1-xl), xu*(1-xu))
            for i in (A,B,C):
                others = [j for j in (A,B,C) if j != i]
                n = linear((1, q(bw|i)), *((2, q(bw|i|j)) for j in others), (6, cij))
                p = p_low if i == A else limits[bw, i][0]
                le(((6*p-1)/(1+3*p), delta), (3, n), (-1, base_z))
            for j,h in ((B,C),(C,B)):
                le((F(1,30000), q(bw)), (-1, q(bw|j)))
                tj, th = q(bw|A|j), q(bw|A|h)
                aj = linear((1,q(bw|j)), (-1,tj), (-1,q(bw|j|h)))
                ah = linear((1,q(bw|h)), (-1,th), (-1,q(bw|j|h)))
                if (z,j) in targets:
                    num = linear((3,q(bw|A|z)), (8*xl,linear((1,th),(-1,cij))),
                                 (8*quad,th), (3*p_low*xl,ah))
                    le((3,num),(-1,q(0)))
                    direct = linear((3,q(bw|A|z)), (8,q(bw|A|h|z)), (3*p_low*xl,ah),
                                    (8*xl,linear((1,th),(-1,q(bw|A|h|z)),(-1,cij))))
                    le((3,direct),(-1,q(0)))
                    upper = limits[bw|A|j, h][1]
                    if upper < 1:
                        num = linear((3,q(bw|A)), (-3/(1-upper),tj), (4,q(bw|A|h|z)),
                                     (3*p_low*xl,ah))
                        le((3,num),(-1,q(0)))
                if (j,z) in targets:
                    pj = limits[bw, j][0]
                    num = linear((3,aj), (8,tj), (8,q(bw|j|h)), (14,cij),
                                 (3*pj,ah), (3*pj/(1+3*pj),delta))
                    le((3,num),(-1,q(0)))
        else:
            t, x = bit['w2'], bit['x']
            r = limits[b,w][0]
            s = {j: limits[b,j][0] for j in (A,B,C)}
            d = linear((1,q(0)),(-1,q(b)),(-1,q(bw)))
            le((1,d),(-F(833,5000),q(b)))
            le((3,d),(3*(2+3*(s[B]+s[C])+8*s[B]*s[C]),q(bw|t)),(-1,q(0)))
            moment_b = linear((3,q(0)),(-2,q(b)),(-1,q(bw)))
            moment_c = linear((6,q(0)),(-5,q(b)),(-3,q(bw)))
            for j in (A,B,C):
                i,h = [i for i in (A,B,C) if i != j]
                le((3*(1+s[i]+s[h]+2*s[i]*s[h]),q(b|j)),(-1,q(0)))
                if j in (B,C):
                    coeff = 1+2*r+(1+3*r)*(s[i]+s[h])+2*(1+4*r)*s[i]*s[h]
                    le((3*coeff,q(b|j)),(-1,q(0)))
                for first in (i,h):
                    if first < j:  # the three head bits are in majority order
                        other = h if first == i else i
                        le((3*s[j],moment_b),(3*s[j]*s[other],moment_c),(-1,q(0)))
            # Joint minority complement via common-pivot association in P.
            joint_loss = self.race(limits, B|C, t)
            if audit is not None:
                audit(B|C, t, joint_loss)
            le((9, joint_loss), (-5, q(0)))
            # Tail includes x before w2; geometric ratios are bounded in the box.
            g1 = q(bw|t|A)
            g2 = q(bw|t|A|x)
            floor = F(25, 63) if self.profile == 'b1-gated' else F(5, 14)
            le((floor, q(bw|t)), (-1, g1))
            upper = limits[bw|t|A, x][1]
            if upper < 1:
                factor = (3/(1-upper) if self.profile == 'b1-gated'
                          else (4-3*upper)/(1-upper)**2)
                # q(b) times the P normalizer 1+mu equals one.
                le((F(4, 9), q(0)), (-1, q(0)), (1, q(b)), (1, q(bw)),
                   (-2, q(bw|t)), (-3, g1), (-factor, g2))
                le((F(5, 9), linear((F(3, 2), q(b)), (-1, q(0)))), (-factor, g2))
        return rows


SURVIVORS = [
    [('z1','u2'), ('z2','u2'), ('x2','u2'), ('u3','z1'), ('u3','z2'),
     ('u3','x2'), ('x2','z2')],
    [('z1','u2'), ('z2','u2'), ('x2','u2'), ('u3','z1'), ('u3','z2'),
     ('x2','u3'), ('x2','z2')],
]


def make(profile, focus):
    if profile[0] == 'head':
        check(len(profile) == 5 and type(profile[1]) is int and type(profile[2]) is int
              and type(profile[3]) is bool, 'invalid head profile')
        core = Core(*profile[1:])
    else:
        check(len(profile) == 1 and profile[0] in AMBIENT,
              'invalid ambient profile')
        core = Ambient(profile[0])
    choices = []
    if focus != 'all':
        check(focus in ('survivor0', 'survivor1') and profile == ['head',3,1,False,'any'],
              'focus requires the unrestricted three-head open arm')
        choices = [(core.bits[u], core.bits[v]) for u, v in SURVIVORS[int(focus[-1])]]
        check([frozenset(p) for p in choices] == [frozenset(p) for p in core.pairs],
              'orientation indexing mismatch')
    return core, choices


def search(core, bounds, choices, budget, known):
    if tuple(choices) in known:
        return known[tuple(choices)]
    if budget[0] <= 0:
        raise base['Unfinished']('node budget exhausted')
    budget[0] -= 1
    rows = core.rows(bounds, choices)
    point, ray = base['phase_one'](rows, len(core.ideals))
    if ray is not None:
        base['check_ray'](rows, ray)
        return {'kind': 'leaf', 'ray': [[i, str(w)] for i, w in sorted(ray.items())]}
    if len(choices) < len(core.pairs):
        u, v = core.pairs[len(choices)]
        return {'kind': 'order', 'children': [
            search(core, bounds, choices+[p], budget, known) for p in ((u, v), (v, u))]}
    tight = core.tighten(bounds)
    exact = {e: point[core.index[e[0]|e[1]]]/point[core.index[e[0]]] for e in core.edges
             if point[core.index[e[0]]] > 0}
    if len(exact) == len(core.edges):
        at_point = {e: (p, p) for e, p in exact.items()}
        if all(value(row, point) <= 0 for row in core.rows(at_point, choices)):
            raise base['Unfinished']('feasible necessary conditions at q = ' + str(
                {s: str(point[i]) for s, i in core.index.items()}))
    # Prefer a box responsible for a violated exact deletion comparison.
    errors = {}
    for left, right in core.order_bounds:
        if left in exact and right in exact and exact[left] > exact[right]:
            for e in (left, right):
                errors[e] = max(errors.get(e, ZERO), exact[left]-exact[right])
    def priority(e):
        size = bin(e[0]).count('1')
        span = tight[e][1]-tight[e][0]
        return span*(F(1,64)+point[core.index[e[0]]])*(1+32*errors.get(e,ZERO))/(1+size)
    edge = max(core.edges, key=priority)
    lo, hi = tight[edge]
    if lo == hi:
        raise base['Unfinished']('no positive-width split')
    mid = (lo+hi)/2
    lo, hi = bounds[edge]
    children = []
    for interval in ((lo, mid), (mid, hi)):
        child = dict(bounds)
        child[edge] = interval
        children.append(search(core, child, choices, budget, {}))
    return {'kind': 'split', 'edge': list(edge), 'mid': str(mid), 'children': children}


def reject_number(token):
    raise ValueError('certificate requires exact rational strings or integers: '+token)


def read_cert(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt', encoding='utf-8') as src:
        return json.load(src, parse_float=reject_number, parse_constant=reject_number)


def replay(cert):
    check(cert['format'] == FORMAT, 'unknown certificate format')
    core, choices = make(cert['profile'], cert['focus'])
    leaves = base['walk'](core, core.initial(), choices, cert['tree'], [0])
    check(type(cert['leaves']) is int and cert['leaves'] == leaves, 'leaf count mismatch')
    return leaves


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--target', choices=('head',)+AMBIENT, default='head')
    cli.add_argument('--heads', type=int, choices=(2,3), default=3)
    cli.add_argument('--arm', type=int, choices=(0,1,2), default=1)
    cli.add_argument('--side', choices=('any','none','3','13'), default='any')
    cli.add_argument('--closed', action='store_true')
    cli.add_argument('--focus', choices=('all','survivor0','survivor1'), default='all')
    cli.add_argument('--budget', type=int, default=3000)
    cli.add_argument('--save')
    cli.add_argument('--reuse', action='append', default=[], help='verified focused tree for a full run')
    cli.add_argument('--replay')
    cli.add_argument('--smoke', action='store_true')
    opt = cli.parse_args()
    if opt.smoke:
        runpy.run_path(os.path.join(_HERE, 'verify_delayone_analytic_3.py'))['audit_models']()
        return 0
    if opt.replay:
        cert = read_cert(opt.replay)
        print('VERIFIED', cert['profile'], cert['focus'], 'leaves', replay(cert))
        return 0
    profile = (['head', opt.heads, opt.arm, opt.closed, opt.side]
               if opt.target == 'head' else [opt.target])
    core, choices = make(profile, opt.focus)
    check(opt.budget > 0, 'positive budget required')
    known = {}
    for path in opt.reuse:
        cert = read_cert(path)
        check(opt.focus == 'all' and cert['profile'] == profile and cert['focus'] != 'all',
              'reuse requires a matching focused certificate and a full search')
        replay(cert)
        _, branch = make(profile, cert['focus'])
        known[tuple(branch)] = cert['tree']
    try:
        tree = search(core, core.initial(), choices, [opt.budget], known)
    except base['Unfinished'] as error:
        print('INCONCLUSIVE', profile, opt.focus, error)
        return 2
    leaves = base['walk'](core, core.initial(), choices, tree, [0])
    cert = dict(format=FORMAT, profile=profile, focus=opt.focus, leaves=leaves, tree=tree)
    if opt.save:
        with open(opt.save, 'x', encoding='utf-8') as dst:
            json.dump(cert, dst, separators=(',', ':'))
    print('EXCLUDED AND REPLAYED', profile, opt.focus, 'leaves', leaves)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())

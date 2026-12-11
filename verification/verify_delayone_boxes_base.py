"""Mac #1: exact prefix-count LP search and independent Farkas-tree replay.

Exact rational Farkas certificate search and replay for head-only singleton delay-one profiles.
A tree covers one specified structural profile. All probabilities use Fraction.
"""
import argparse
import gzip
import json
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

ZERO, ONE = F(0), F(1)
CONST = -1


def check(ok, message):
    if not ok:
        raise ValueError(message)


def unit(i):
    return {i: ONE}


def linear(*terms):
    out = defaultdict(F)
    for scale, row in terms:
        for i, value in row.items():
            out[i] += scale*value
    return {i: v for i, v in out.items() if v}


def plus(*rows):
    return linear(*((1, row) for row in rows))


def value(row, point):
    return sum((a*(ONE if i == CONST else point[i]) for i, a in row.items()), ZERO)


class Core:
    def __init__(self, m, arm, closed, side):
        check(m in (2, 3) and arm in (0, 1, 2), "unsupported target")
        check(side in ('any', 'none', '3', '13') and (m == 3 or side == 'any'),
              "the side profile describes deletion of heads 1 and 3")
        self.m = m
        k = 5-m
        heads = tuple('u'+str(i+1) for i in range(m))
        private = tuple('z'+str(i+1) for i in range(k))
        pred = {v: () for v in heads}
        pred.update({v: ('u1',) for v in private})
        line = ['z1']
        for j in range(arm):
            line.append('x'+str(j+2))
            pred[line[-1]] = (line[-2],)
        if m == 2:
            pred['y'] = ('u2',)
        if side in ('3', '13'):
            pred['g'] = ('u3',) if side == '3' else ('u1', 'u3')
        self.names = list(pred)
        self.bits = {v: 1 << i for i, v in enumerate(pred)}
        bit = self.bits
        self.headmask = sum(bit[h] for h in heads)
        full = sum(bit.values())
        prereq = {}
        for name, parents in pred.items():
            prereq[bit[name]] = 0
            for parent in parents:
                prereq[bit[name]] |= bit[parent] | prereq[bit[parent]]
        self.prereq = prereq
        self.ideals = [s for s in range(full+1)
                       if all(not (s & a) or not (needed & ~s) for a, needed in prereq.items())]
        self.index = {s: i for i, s in enumerate(self.ideals)}
        self.avail = {s: tuple(a for a, p in prereq.items() if not s & a and not p & ~s)
                      for s in self.ideals}
        self.edges = [(s, a) for s in self.ideals for a in self.avail[s]]
        self.complete = {0, bit['u1']}
        prefix = bit['u1']
        for j, v in enumerate(line):
            prefix |= bit[v]
            if j < arm or closed or arm == 0:
                self.complete.add(prefix)
        if m == 2:
            self.complete.add(bit['u2'])
        if side != 'any':
            self.complete.update((bit['u3'], bit['u1'] | bit['u3']))
        self.complete.update(s for s in self.ideals if len(self.avail[s]) == 4)
        self.order_bounds = []
        for s, a in self.edges:
            for b in self.avail[s]:
                if a != b:
                    self.order_bounds.append(((s, a), (s|b, a)))
            for b in self.avail[s|a]:
                if b not in self.avail[s]:
                    self.order_bounds.append(((s|a, b), (s, a)))
        self.fixed = [(bit[h], bit[g]) for g, h in combinations(heads, 2)]
        self.fixed += [(bit[h], bit[g]) for g, h in combinations(private, 2)]
        if m == 2:
            self.fixed += [(bit[z], bit['u2']) for z in private]
        self.pairs = [(a, b) for a, b in combinations(bit.values(), 2)
                      if not (prereq[a] & b or prereq[b] & a)
                      and (a, b) not in self.fixed and (b, a) not in self.fixed]
        # Histories with the same ideal can have different orders and head runs.
        # The first unnamed point always ends the initial run, if still active.
        self.weights = defaultdict(int)
        self.decided = defaultdict(lambda: defaultdict(int))
        self.w_after = defaultdict(lambda: defaultdict(int))
        tested = self.fixed + self.pairs + [(b, a) for a, b in self.pairs]
        def visit(s, word, d):
            if s not in self.complete:
                w = d+2
                self.weights[s] += w
                pos = {v: i for i, v in enumerate(word)}
                for a, b in tested:
                    if a in pos and (b not in pos or pos[a] < pos[b]):
                        self.decided[(a, b)][s] += w
                for i, a in enumerate(word[:d]):
                    self.w_after[a][s] += d-i
            for a in self.avail[s]:
                visit(s|a, word+(a,), d+int(len(word) == d and bool(a & self.headmask)))
        visit(0, (), 0)
        self.stop = {s: linear((1, self.q(s)), *((-1, self.q(s|a)) for a in self.avail[s]))
                     for s in self.ideals}
        self.Z = linear(*((w, self.stop[s]) for s, w in self.weights.items()))

    def q(self, s):
        return unit(self.index[s])

    def initial(self):
        return {e: (ZERO, ONE) for e in self.edges}

    def tighten(self, bounds):
        # Each pass is sound in isolation. A fixed pass count controls cost.
        t = dict(bounds)
        for _ in range(4):
            old = dict(t)
            for e, g in self.order_bounds:
                l, h = t[e]
                L, H = t[g]
                t[e], t[g] = (l, min(h, H)), (max(L, l), H)
            for s, avail in self.avail.items():
                lower = sum((t[s, a][0] for a in avail), ZERO)
                upper = sum((t[s, a][1] for a in avail), ZERO)
                for a in avail:
                    l, h = t[s, a]
                    left = max(l, 1-upper+h) if s in self.complete else l
                    t[s, a] = (left, min(h, 1-lower+l))
            if any(l > h for l, h in t.values()):
                return None
            if t == old:
                break
        return t

    def rows(self, bounds, choices, audit=None):
        bounds = self.tighten(bounds)
        if bounds is None:
            return [unit(CONST)]
        rows = []
        def ge(row):
            rows.append(linear((-1, row)))
        def equal(row):
            rows.extend((row, linear((-1, row))))
        q = self.q
        equal(linear((1, q(0)), (-1, unit(CONST))))
        for s in self.ideals:
            (equal if s in self.complete else ge)(self.stop[s])
            for a in self.avail[s]:
                l, h = bounds[s, a]
                ge(linear((1, q(s|a)), (-l, q(s))))
                ge(linear((h, q(s)), (-1, q(s|a))))
        def minority(numerator):
            rows.append(linear((3, numerator), (-1, self.Z)))
        def compare(a, b, numerator):
            if audit is not None:
                audit(a, b, numerator)
            minority(numerator)
        bit = self.bits
        for j in range(1, self.m+1):
            counts = self.w_after[bit['u'+str(j)]]
            minority(linear(*((w, self.stop[s]) for s, w in counts.items())))
        # First w has exactly one lift per R-word. b precedes w in majority.
        minority(q(0))
        targets = self.fixed + choices
        numerators = {}
        for a, b in targets:
            @lru_cache(None)
            def after(s):
                if s & (a|b):
                    raise ValueError("comparison already decided")
                rates = [(bounds[s, v][0], ONE if v == a else ZERO if v == b else after(s|v))
                         for v in self.avail[s]]
                return sum((l*z for l, z in rates), ZERO) + (1-sum(l for l, _ in rates))*min(z for _, z in rates)
            counts = self.decided[a, b].copy()
            for s, w in self.weights.items():
                if not s & (a|b):
                    counts[s] = w*after(s)
            numerator = linear(*((w, self.stop[s]) for s, w in counts.items()))
            numerators[a, b] = numerator
            compare(a, b, numerator)
        if self.m == 2:
            h1, h2 = bit['u1'], bit['u2']
            both = h1|h2
            zs = [bit[name] for name in ('z1', 'z2', 'z3')]
            for i, zi in enumerate(zs):
                rest = [z for z in zs if z != zi]
                v = min(ONE, sum(bounds[both, z][1] for z in rest))
                if v < 1:
                    compare(zi, h2, linear((3, q(h1)), (-3/(1-v), q(both))))
                for zj in zs[i+1:]:
                    other = next(z for z in rest if z != zj)
                    vj, vl = bounds[both, zj][0], bounds[both, other][0]
                    compare(zj, zi, linear((3, q(h1|zj)), (11*vj*(1+vl), q(h2)),
                                           (3*vj*(vl-1), q(both))))
        if self.m == 3:
            h1, h2, h3 = [bit['u'+str(i)] for i in (1, 2, 3)]
            heads = [h1, h2, h3]
            p = {i: q(i) for i in heads}
            c = q(self.headmask)
            A = {i: linear((1, p[i]), *((-1, q(i|j)) for j in heads if j != i))
                 for i in heads}
            def b(i, j):
                return linear((1, q(i|j)), (-1, c))
            ge(linear((F(4, 5), q(0)), (-1, p[h1])))
            ge(linear((1, p[h1]), (-F(5, 11), q(0))))
            ge(linear((6, plus(*A.values())), (-30, c)))
            ge(linear((1, A[h1]), (-1, A[h2]), (-2*bounds[0, h2][0], A[h3]),
                      (-4, b(h2, h3)), (-5, c)))
            ge(linear((101, q(0)), (-53, linear((1, self.Z), (-2, q(0))))))
            z1, z2 = bit['z1'], bit['z2']
            coeff = linear((3, p[h1]), (8, b(h1, h2)), (8, b(h1, h3)),
                           (30, c), (3, A[h2]), (3, A[h3]), (8, b(h2, h3)))
            compare(z2, z1, linear((bounds[h1, z2][0], coeff)))
            for z, other in ((z1, z2), (z2, z1)):
                l, u = bounds[h1, z]
                quad = min(l*(1-l), u*(1-u))
                for j, h in ((h2, h3), (h3, h2)):
                    if (z, j) in numerators:
                        compare(z, j, linear((3*(1+bounds[h1, other][0]), q(h1|z)),
                                             (8*l, b(h1, h)), (8*quad, q(h1|h)),
                                             (3*bounds[0, h1][0]*l, A[h])))
                    if (j, z) in numerators:
                        compare(j, z, linear((3, A[j]), (8, b(h1, j)), (8, b(j, h)),
                                             (30, c), (3*bounds[0, j][0], A[h])))
        return rows


def phase_one(rows, n):
    # Dictionary equations are A*x + slack = b, all variables nonnegative.
    basis = list(range(n, n+len(rows)))
    A = [{j: v for j, v in row.items() if j != CONST and v} for row in rows]
    b = [-row.get(CONST, ZERO) for row in rows]
    while True:
        bad = [i for i, rhs in enumerate(b) if rhs < 0]
        if not bad:
            point = [ZERO]*n
            for i, label in enumerate(basis):
                if label < n:
                    point[label] = b[i]
            return point, None
        i = min(bad, key=basis.__getitem__)
        enter = min((j for j, v in A[i].items() if v < 0), default=None)
        if enter is None:
            ray = {j-n: v for j, v in A[i].items() if j >= n}
            if basis[i] >= n:
                ray[basis[i]-n] = ONE
            return None, ray
        pivot = A[i].pop(enter)
        A[i][basis[i]] = ONE
        pivot_row = {j: v/pivot for j, v in A[i].items()}
        b[i] /= pivot
        A[i], basis[i] = pivot_row, enter
        for k, row in enumerate(A):
            if k == i or enter not in row:
                continue
            factor = row.pop(enter)
            b[k] -= factor*b[i]
            for j, v in pivot_row.items():
                new = row.get(j, ZERO)-factor*v
                if new:
                    row[j] = new
                else:
                    row.pop(j, None)


def check_ray(rows, ray):
    check(all(0 <= i < len(rows) and w > 0 for i, w in ray.items()), "bad multiplier")
    row = linear(*((w, rows[i]) for i, w in ray.items()))
    check(row.get(CONST, ZERO) > 0 and all(v >= 0 for i, v in row.items() if i != CONST),
          "nonseparating Farkas ray")


def audit_core(core):
    # A shared successor outside the marks can intervene before a tested pair.
    pred = dict(core.prereq)
    extra = 1 << len(pred)
    pred[extra] = core.bits['z2'] | core.bits['u2']
    full = sum(pred)
    @lru_cache(None)
    def count(s):
        if s == full:
            return 1
        return sum(count(s|a) for a, parents in pred.items() if not s&a and not parents & ~s)
    total = count(0)
    pt = [F(count(s), total) for s in core.ideals]
    exact = {(s, a): F(count(s|a), count(s)) for s, a in core.edges}
    limits = {e: (r, r) for e, r in exact.items()}
    check(core.tighten(limits) is not None, "real completion ratios rejected")
    wins = defaultdict(int)
    def visit(s, word, d):
        if s == full:
            for a, b in combinations(word, 2):
                wins[a, b] += d+2
            return d+2
        return sum(visit(s|a, word+(a,), d+int(len(word)==d and bool(a&core.headmask)))
                   for a, p in pred.items() if not s&a and not p & ~s)
    check(value(core.Z, pt) == F(visit(0, (), 0), total), "word normalizer")
    def audit(a, b, row):
        check(total*value(row, pt) <= wins[a, b], "invalid lower bound on pair "+str((a,b)))
    for choices in (core.pairs, [(b, a) for a, b in core.pairs]):
        core.rows(limits, choices, audit)


class Unfinished(Exception):
    pass


def walk(core, bounds, choices, node, remaining):
    replay = node is not None
    if not replay:
        if remaining[0] == 0:
            raise Unfinished("node budget exhausted")
        remaining[0] -= 1
    rows = core.rows(bounds, choices)
    if replay:
        kind = node['kind']
        if kind == 'leaf':
            check_ray(rows, {int(i): F(v) for i, v in node['ray']})
            return 1
    else:
        point, ray = phase_one(rows, len(core.ideals))
        if ray is not None:
            check_ray(rows, ray)
            return {'kind': 'leaf', 'ray': [[i, str(w)] for i, w in sorted(ray.items())]}
        kind = 'order' if len(choices) < len(core.pairs) else 'split'
    if kind == 'order':
        check(len(choices) < len(core.pairs), "extra order split")
        a, b = core.pairs[len(choices)]
        sub = [(bounds, choices+[(a, b)]), (bounds, choices+[(b, a)])]
        info = {}
    else:
        check(kind == 'split', "unknown node")
        if replay:
            edge, mid = tuple(node['edge']), F(node['mid'])
        else:
            tight = core.tighten(bounds)
            if all(point[core.index[s]] > 0 for s in core.ideals):
                exact = {e: (point[core.index[e[0]|e[1]]] / point[core.index[e[0]]],)*2
                         for e in core.edges}
                if all(value(row, point) <= 0 for row in core.rows(exact, choices)):
                    raise Unfinished("feasible relaxation; q by ideal mask " +
                                     repr([(s, str(point[core.index[s]])) for s in core.ideals]))
            def priority(e):
                l, h = tight[e]
                size = bin(e[0]).count('1')
                return (h-l)*(F(1, 64)+point[core.index[e[0]]])/(1+size)
            edge = max(core.edges, key=priority)
            l, h = tight[edge]
            if l == h:
                raise Unfinished("no further probability split")
            mid = (l+h)/2
        l, h = bounds[edge]
        check(l < mid < h, "invalid box split")
        left, right = dict(bounds), dict(bounds)
        left[edge], right[edge] = (l, mid), (mid, h)
        sub = [(left, choices), (right, choices)]
        info = {'edge': list(edge), 'mid': str(mid)}
    if replay:
        check(len(node['children']) == 2, "incomplete partition")
    children = [walk(core, b, c, node['children'][i] if replay else None, remaining)
                for i, (b, c) in enumerate(sub)]
    return sum(children) if replay else dict(kind=kind, children=children, **info)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--heads', type=int, choices=(2, 3), default=3)
    parser.add_argument('--arm', type=int, choices=(0, 1, 2), default=1)
    parser.add_argument('--closed', action='store_true', help='no further private letter after the named arm')
    parser.add_argument('--side', choices=('any', 'none', '3', '13'), default='any')
    parser.add_argument('--budget', type=int, default=3000)
    parser.add_argument('--save', help='write a complete exact certificate to a new file')
    parser.add_argument('--replay', help='check a saved certificate; uses its structural profile')
    parser.add_argument('--smoke', action='store_true')
    args = parser.parse_args()
    if args.smoke:
        for rows, expected in (([{0: -ONE, CONST: ONE}, {0: ONE}], False),
                               ([{0: -ONE, CONST: ONE}, {0: ONE, CONST: -2*ONE}], True)):
            pt, ray = phase_one(rows, 1)
            check((pt is not None) == expected, "dictionary smoke test")
            if ray is not None:
                check_ray(rows, ray)
            else:
                check(all(value(row, pt) <= 0 for row in rows), "bad feasible point")
        for m in (2, 3):
            core = Core(m, 1, False, 'any')
            rows = core.rows(core.initial(), core.pairs)
            audit_core(core)
            print("model", m, "ideals", len(core.ideals), "rows", len(rows))
        try:
            check_ray([unit(0)], {})
        except ValueError:
            print("exact LP smoke PASS, corrupt ray rejected")
            return 0
        raise RuntimeError("empty ray accepted")
    if args.replay:
        opener = gzip.open if args.replay.endswith('.gz') else open
        with opener(args.replay, 'rt', encoding='utf-8') as stream:
            cert = json.load(stream)
        check(cert['version'] == 1, "unknown format")
        core = Core(*cert['profile'])
        print("VERIFIED leaves", walk(core, core.initial(), [], cert['tree'], [0]),
              "profile", cert['profile'])
        return 0
    check(args.budget > 0, "positive node budget required")
    profile = [args.heads, args.arm, args.closed, args.side]
    core = Core(*profile)
    remaining = [args.budget]
    try:
        tree = walk(core, core.initial(), [], None, remaining)
    except Unfinished as err:
        print("INCONCLUSIVE", str(err), "profile", profile)
        return 2
    leaves = walk(core, core.initial(), [], tree, [0])
    if args.save:
        with open(args.save, 'x', encoding='utf-8') as stream:
            json.dump(dict(version=1, profile=profile, tree=tree), stream, separators=(',', ':'))
    print("EXCLUDED AND REPLAYED", profile, "leaves", leaves)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())

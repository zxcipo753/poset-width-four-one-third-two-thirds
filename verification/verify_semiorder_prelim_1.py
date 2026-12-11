"""Exact standalone arithmetic for the 3-semiorder seam inequalities and finite obstruction fixtures."""

from dataclasses import dataclass
from copy import deepcopy
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


def require(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Alg:
    """Value at the positive root of t^4 + 3t^3 + t^2 + t - 1."""

    coeff: tuple

    @staticmethod
    def coerce(value):
        return value if isinstance(value, Alg) else Alg((value, 0, 0, 0))

    def __add__(self, other):
        other = self.coerce(other)
        return Alg(tuple(x + y for x, y in zip(self.coeff, other.coeff)))

    __radd__ = __add__

    def __neg__(self):
        return Alg(tuple(-x for x in self.coeff))

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return self.coerce(other) + (-self)

    def __mul__(self, other):
        other = self.coerce(other)
        p = [0] * 7
        for i, a in enumerate(self.coeff):
            for j, b in enumerate(other.coeff):
                p[i+j] += a*b
        for i in (6, 5, 4):
            for j, factor in enumerate((1, -1, -1, -3)):
                p[i-4+j] += factor*p[i]
        return Alg(tuple(p[:4]))

    __rmul__ = __mul__

    def interval(self):
        lower = sum(a * (LO if a >= 0 else HI)**i
                    for i, a in enumerate(self.coeff))
        upper = sum(a * (HI if a >= 0 else LO)**i
                    for i, a in enumerate(self.coeff))
        return lower, upper


LO = Q(4580046149505443, 10**16)
HI = LO + Q(1, 10**16)
T = ((1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (1, 0, 0, 0))
t = Alg((0, 1, 0, 0))
d = t
b = t + t*t
g = 2*t*t + t*t*t
right = (1, b, g, d)


def dot(u, v):
    return sum(a*c for a, c in zip(u, v))


def affine(row, point):
    return row[0] + dot(row[1:], point)


def linearize(func):
    origin = func(0, 0, 0)
    return (origin, func(1, 0, 0)-origin, func(0, 1, 0)-origin,
            func(0, 0, 1)-origin)


def poly_slacks():
    """Each returned row is Z minus three times an inversion numerator."""
    def seam(x, y, k):
        return (1, y+k, y, x+k)

    den = linearize(lambda x, y, k: dot(seam(x, y, k), right))
    nums = [linearize(f) for f in (
        lambda x, y, k: (x+k)*d + k*b,
        lambda x, y, k: (y+k)*b + y*t*d + k*d,
        lambda x, y, k: (y+k)*t*d + y*g,
    )]
    early = (t*b+t*t*d, 0, g, 0)
    reward = tuple(t*t*t*u for u in (3+3*d, 1+2*d, 0, 1+2*d))
    nums.append(linearize(lambda x, y, k: dot(seam(x, y, k), early)))
    for _ in range(4):
        nums.append(linearize(lambda x, y, k: dot(seam(x, y, k), reward)))
        reward = tuple(t*dot(row, reward) for row in T)
    seam_inversion = linearize(lambda x, y, k: (1+d)*x + d*k)
    nums.append(seam_inversion)
    slacks = [tuple(z-3*v for z, v in zip(den, num)) for num in nums]
    return den, nums, slacks


def upper_row(row):
    """An integer outer halfspace, since all three variables are nonnegative."""
    scale = 10**10
    result = []
    for coefficient in row:
        upper = Alg.coerce(coefficient).interval()[1] * scale
        result.append(-((-upper.numerator) // upper.denominator))
    return tuple(result)


class Polytope:
    """Clip a rational unit cube along its edges. Store tight face indices."""

    def __init__(self):
        self.rows = [(0, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 0),
                     (1, 0, -1, 0), (0, 0, 0, 1), (1, 0, 0, -1)]
        self.vertices = {
            p: {i for i, row in enumerate(self.rows) if affine(row, p) == 0}
            for p in product((Q(0), Q(1)), repeat=3)
        }

    def clip(self, row):
        index = len(self.rows)
        signs = {p: affine(row, p) for p in self.vertices}
        keep = {p: faces | ({index} if signs[p] == 0 else set())
                for p, faces in self.vertices.items() if signs[p] >= 0}
        for p, a in signs.items():
            if a <= 0:
                continue
            for q, bval in signs.items():
                if bval >= 0:
                    continue
                common = self.vertices[p] & self.vertices[q]
                if len(common) < 2:
                    continue
                # Every edge has at least two tight supporting planes.
                # An extra chord is harmless: its intersection is feasible.
                crossing = tuple((a*y-bval*x)/(a-bval) for x, y in zip(p, q))
                keep[crossing] = common | {index}
        self.rows.append(row)
        self.vertices = keep


def cap_polytope():
    def quartic(z):
        return z**4 + 3*z**3 + z*z + z - 1

    require(quartic(LO) < 0 < quartic(HI), "quartic isolation")
    require(all(t*dot(row, right) == Alg.coerce(v) for row, v in zip(T, right)),
            "right eigenvector")
    den, nums, rows = poly_slacks()
    simplex = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (Q(1, 2),)*3)
    for num in nums[:8]:
        half = tuple(z-2*v for z, v in zip(den, num))
        require(all(Alg.coerce(affine(half, p)).interval()[0] > 0 for p in simplex),
                "seam orientation")
    require(positive(t*(b-g)) and positive(g-t*t*d), "early distance two")
    require(positive(3-b) and positive(1-b), "later distance two")
    poly = Polytope()
    for row in ((1, -1, -1, 0), (0, 1, 0, -1), (0, 0, 1, -1)):
        poly.clip(row)
    for row in rows[:8]:
        poly.clip(upper_row(row))
    reverse = (1, -1, -1, 0)  # q <= 1-X-Y
    half = tuple(z-2*(v+u) for z, v, u in zip(den, nums[-1], reverse))
    require(all(Alg.coerce(affine(half, p)).interval()[0] > 0 for p in poly.vertices),
            "cap pair orientation")
    poly.clip(upper_row(rows[-1]))
    return poly, rows[-1]


class Band:
    """Transitions of a specified periodic relation on Z, with largest gap h."""

    def __init__(self, h, period, precedes):
        self.h = h
        self.period = period
        self.precedes = precedes

    @lru_cache(maxsize=None)
    def steps(self, phase, state):
        # The least missing label has phase (phase - len(state)) modulo period.
        base = phase-len(state)
        occupied = set(state)
        result = []
        for j in range(self.h+1):
            if j in occupied or any(i not in occupied and self.precedes(base+i, base+j)
                                    for i in range(j)):
                continue
            after = occupied | {j}
            first = 0
            while first in after:
                first += 1
            target = tuple(sorted(i-first for i in after if i > first))
            result.append((j, target))
        return result

    def states(self, rank):
        states = {()}
        for i in range(rank-2*self.h, rank):
            states = {target for state in states
                      for _, target in self.steps(i % self.period, state)}
        return sorted(states)

    def ratios(self, start, end, smaller):
        """Exact range of reversal probabilities over both boundary ideals."""
        require(start+self.h < smaller and end-self.h > smaller+1,
                "comparison must be internal")
        ends = set(self.states(end))
        least, greatest = Q(1), Q(0)
        for first in self.states(start):
            paths = {first: (1, 0)}
            for i in range(start, end):
                following = {}
                for state, (total, hits) in paths.items():
                    base = i-len(state)
                    pending = base <= smaller and smaller-base not in state
                    for j, target in self.steps(i % self.period, state):
                        old_total, old_hits = following.get(target, (0, 0))
                        event = (base+j == smaller+1 and pending)
                        following[target] = (old_total+total,
                                             old_hits+(total if event else hits))
                paths = following
            require(set(paths) == ends, "unreachable endpoint ideal")
            for total, hits in paths.values():
                p = Q(hits, total)
                least, greatest = min(least, p), max(greatest, p)
        return least, greatest


def ladder(pattern):
    return Band(3, len(pattern), lambda i, j: j-i >= pattern[i % len(pattern)])


def additive(gaps):
    return Band(max(gaps), 1, lambda i, j: i < j and j-i not in gaps)


def positive(value):
    return Alg.coerce(value).interval()[0] > 0


def cap_bounds():
    poly, qrow = cap_polytope()
    den, _, slacks = poly_slacks()

    moment_poly = deepcopy(poly)
    q_target = Q(1136,10000)
    moment_poly.clip(upper_row((qrow[0]-3*q_target,*qrow[1:])))
    require(bool(moment_poly.vertices) and
            all(x*(x-k) < q_target*k for x,y,k in moment_poly.vertices),
            "geometric insertion moment")
    last_poly = deepcopy(poly)
    last_target = Q(48,100)
    last_poly.clip((0,1,0,-1-last_target))
    last_poly.clip(upper_row((*qrow[:3],qrow[3]-3*last_target)))
    require(not last_poly.vertices, "true maximum last-mass bound")

    def check_vertices(test, name):
        require(bool(poly.vertices) and all(test(*p) for p in poly.vertices), name)

    check_vertices(lambda x,y,k: Q(280,1000)<x<Q(389,1000)
                   and Q(447,1000)<y<Q(479,1000), "initial rectangle")
    for a, h in ((Q(280,1000), Q(447,1000)), (Q(389,1000), Q(479,1000))):
        poly.clip((a*h, -h, -a, 1))
    check_vertices(lambda x,y,k: Q(177,1000)<k and x+y<Q(8584,10000),
                   "two maximal deletions: outer bound")
    # q >= k*U, U=1-X-Y. Use the indicated lower bounds on k and U.
    l, u = Q(177,1000), Q(141,1000)
    lower = (l-l*u, -l, -l, u)
    strengthened = upper_row(tuple(a-3*v for a, v in zip(qrow, lower)))
    poly.clip(strengthened)
    support = (upper_row(slacks[3]), upper_row(slacks[5]), strengthened)
    combined = tuple(dot((16937,60191,3123), col) for col in zip(*support))
    require(combined == (84260168353126, -100010109623793, -99993704565189,
                         -5585371646), "three-row certificate")
    require(1000*combined[0] < 843*min(-combined[1],-combined[2]),
            "standalone mass bound")

    def bounds(x, y, k):
        p = (x, y, k)
        limit = affine(qrow, p)
        return (2809 < 10000*x < 3652 and 4478 < 10000*y < 4782
                and 1861 < 10000*k < 2179 and 7287 < 10000*(x+y) < 8426
                and 5158*x < 10000*k < 7584*x and 3945*y < 10000*k < 4797*y
                and positive(3*Q(1257,10000)-limit)
                and positive(3*Q(59,100)*k-limit)
                and 1091*y < 1000*(1-y) < 1234*y)

    check_vertices(bounds, "strengthened cap bounds")
    require(Q(1861,10000)*(1-Q(8426,10000)) > Q(29,1000), "positive lower q")
    e = b+g

    def unions(x, y, k):
        z = affine(den, (x,y,k))
        hx = 1-x-y+(1+e)*(y-k)
        hy = 1-x-y+(1+d)*(x-k)
        return (positive(hx-Q(3813,10000)*z) and positive(Q(413,1000)*z-hx)
                and positive(hy-Q(1933,10000)*z) and positive(Q(2253,10000)*z-hy)
                and positive(2*z-3*Q(8,5)*(1+2*b+g)*(1-x-y)))

    check_vertices(unions, "marked vertices versus the last unmarked letter")
    poly.clip(upper_row(tuple(a-3*v for a, v in zip(qrow, (0,1,0,-1)))))
    check_vertices(lambda x,y,k: x<Q(308,1000) and y<Q(465,1000)
                   and k>Q(205,1000) and x+y<Q(771,1000), "unique maximum of I_y")

    p = tuple(Q(n,10**6) for n in (281064,447866,213028))
    x, y, k = p
    q = Q(1252,10000)
    require(all(positive(affine(row, p)) for row in slacks[:8])
            and positive(affine(qrow,p)-3*q) and 0<q<1-x-y and k<min(x,y)
            and k>Q(16,15)*x*y and x<Q(2815,10000) and y<Q(448,1000)
            and q>Q(1,8) and 1-x-y>Q(2705,10000), "relaxation counterpoint")


def cap_families():
    m = 2**16
    xb, yb, kb, qb = t*t+t*t*t, t, t*t, t*t*t
    center = (xb,yb,kb)
    den, _, slacks = poly_slacks()
    require((1, yb+kb, yb, xb+kb) == (1,b,t,g), "bulk seam row")
    z = affine(den, center)
    for value, n in ((z,1918225),(1-xb-yb,236152),(qb,96074)):
        require(positive(value-Q(n,10**6)) and positive(Q(n+1,10**6)-value),
                "bulk normalization or residual")
    require((qb+xb+(xb+kb)*d) == t*(b+g+t*t), "bulk pair numerator")
    require(positive(3-(1+2*b+g)) and positive(2*b+g-2*d)
            and positive(2*b+g-d), "cap weight bound")

    row = (1,0,0,0)
    pure = []
    for _ in range(44):
        pure.append(row[0])
        row = tuple(dot(row, col) for col in zip(*T))
    def count(n):
        return pure[n-1]+pure[n-2]
    eps = Q(1,10**6)
    for n in range(40,44):
        ordinary = (count(n-2)+count(n-3), count(n-1), count(n-2), count(n-3))
        for num, target in zip(ordinary, (*center,qb)):
            require(positive(num-(target-eps)*count(n))
                    and positive((target+eps)*count(n)-num), "four recurrence seeds")
    power = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
    powers = [power]
    for _ in range(4):
        power = tuple(tuple(dot(row,col) for col in zip(*T)) for row in power)
        powers.append(power)
    require(all(powers[4][i][j] == sum(c*p[i][j] for c,p in zip((1,3,1,1),powers))
                for i in range(4) for j in range(4)), "positive recurrence")
    error = eps + Q(9,m+1)
    for i, row in enumerate(slacks):
        excess = affine(row, center) - (3*qb if i == 8 else 0)
        norm = sum(max(abs(v) for v in Alg.coerce(a).interval()) for a in row[1:])
        require(positive(excess-error*(norm+(3 if i == 8 else 0))), "cap family seam")
    require(positive(kb-error-Q(m+1,m)*(xb+error)*(yb+error)), "family deletion")
    require(positive(3*(m-8)-2*(m+5)*(1+t)), "favored bottom in both families")
    require(Q(m-9,2*(m+5))>Q(499,1000) and Q(m+2,2*(m-8))<Q(501,1000),
            "median comparison in both families")


def ideal_layer(pred, allowed, rank):
    """Integer path counts to one ideal layer of a specified finite order."""
    layer = {0: 1}
    letters = [(1 << j, row) for j, row in enumerate(pred) if allowed & (1 << j)]
    for _ in range(rank):
        following = {}
        for mask, count in layer.items():
            for bit, row in letters:
                if not mask & bit and not row & ~mask:
                    target = mask | bit
                    following[target] = following.get(target, 0) + count
        layer = following
    return layer


def finite_cap_check(chain):
    """Recount the nine numerators independently on each fixed eight-point fixture."""
    old = (1,0,2,3,4,5,6,7)  # 0 is the added letter, and old 5 is z.
    pred = []
    for j in old:
        if j == 0:
            pred.append(1)
        else:
            row = sum(1 << i for i, a in enumerate(old)
                      if a and (j-a >= 3 or (a,j) == (1,3)))
            pred.append(row | (2 if chain and j == 5 else 0))
    c = len(pred)
    x, y = c-2, c-1
    full = (1 << c)-1
    backwards = pred[:]
    backwards[x] |= 1 << y

    def count(rows, mask):
        return ideal_layer(rows, mask, bin(mask).count("1"))[mask]

    n = count(pred, full)
    mx = count(pred, full ^ (1 << x))
    my = count(pred, full ^ (1 << y))
    k = count(pred, full ^ (1 << x) ^ (1 << y))
    q = Q(count(backwards, full)-mx,n)
    point = tuple(Q(v,n) for v in (mx,my,k))
    den, nums, _ = poly_slacks()
    end = c+8
    pred.extend((1 << (j-2))-1 for j in range(c,end+2))
    states = ((1 << end)-1, (1 << (end-1))-1 | 1 << end,
              (1 << (end-1))-1 | 1 << (end+1),
              (1 << (end-2))-1 | 1 << (end-1) | 1 << end)

    def total(pair=None):
        rows = pred[:]
        if pair is not None:
            a, h = pair
            rows[a] |= 1 << h
        layer = ideal_layer(rows,(1 << len(rows))-1,end)
        require(set(layer).issubset(states), "fixed cap terminal states")
        return dot([layer.get(state,0) for state in states],right)

    unrestricted = total()
    pairs = [(x,c),(y,c),(y,c+1)] + [(i,i+1) for i in range(c,c+5)] + [(x,y)]
    for i,(pair,row) in enumerate(zip(pairs,nums)):
        num = affine(row,point) + (q if i == 8 else 0)
        require(total(pair)*affine(den,point) == unrestricted*num, "fixed cap numerator")


def check_range(band, start, end, index, scale, floor, ceiling):
    low, high = band.ratios(start, end, index)
    require(floor < scale*low <= scale*high < ceiling, "boundary message certificate")


def bulk_windows():
    for pat, limits in (((4,4,4),(3557,3912)), ((4,4,3),(3497,3658)),
                        ((4,3,3),(3460,3467))):
        check_range(ladder(pat), -8,10,0,10000,*limits)
    rows = (((),3647,3650), ((5,),3822,3888), ((6,),3721,3737),
            ((7,),3698,3705), ((5,6),3836,4018), ((5,7),3709,4436),
            ((6,7),3794,3906), ((5,6,7),3934,4460))
    for extra, low, high in rows:
        check_range(additive({1,2,3,*extra}), -20,22,0,10000,low,high)
    defect = Band(3,64,lambda i,j: j-i >= 3 and not (i % 64 == 0 and j-i == 3))
    for index in (0,2):
        check_range(defect, -12,16,index,100000,42690,42714)

    def sparse_band(step, width, missing):
        return Band(width,64,lambda i,j: j-i >= step and (i % 64,j-i) not in missing)

    three = sparse_band(3,4,{(0,4),(2,3)})
    for index, low, high in ((0,39297,39326),(2,41232,41244),(3,40278,40301)):
        check_range(three,-12,18,index,100000,low,high)
    two = sparse_band(2,3,{(0,2),(1,2),(0,3),(62,3)})
    for index, low, high in ((-2,38194,38198),(0,47555,47556)):
        check_range(two,-12,16,index,100000,low,high)
    check_range(Band(4,1,lambda i,j:j-i>=3),-24,26,0,10**7,3326355,3326359)
    check_range(Band(3,1,lambda i,j:j-i>=2),-15,17,0,10**6,276393,276394)
    for period, regular, target in ((2**17,Q(33264,100000),Q(1,3)),
                                    (2**15,Q(276394,10**6),Q(28,100))):
        require(((period-97)*regular+97)/period < target, "period mean")

    # Only a bounded neighborhood can violate the two profile inclusions.
    # These direct checks also verify the named antichains and induced 2+2s.
    for order, antichain, square, exceptions in (
        (three, (2,3,4,5), (0,3,1,4), {(0,1),(3,4)}),
        (two, (0,1,2,3), (-2,0,-1,1), {(-2,-1),(0,1)}),
    ):
        less = order.precedes
        require(all(not less(i,j) for i in antichain for j in antichain),
                "sparse four-antichain")
        a,b1,c,d1 = square
        require({(i,j) for i in square for j in square if less(i,j)} == {(a,b1),(c,d1)},
                "sparse induced square")
        conflicts = set()
        for i in range(-10,11):
            for j in range(i+1,i+order.h+1):
                if less(i,j):
                    continue
                near = range(i-order.h-1,j+order.h+2)
                if any((less(v,i) and not less(v,j)) or (less(j,v) and not less(i,v))
                       for v in near):
                    conflicts.add((i,j))
                else:
                    require(any(less(v,i) != less(v,j) or less(i,v) != less(j,v)
                                for v in near), "distinct profiles")
        require(conflicts == exceptions, "natural majority orientation")


def cut_example():
    # A = {1,2,3,4}, lower exterior 0, upper exterior 5.
    edges = {(0,1),(2,5)}
    chains = ((0,1),(2,5),(3,),(4,))
    require(set().union(*map(set, chains)) == set(range(6))
            and all((a,b) in edges for ch in chains for a,b in zip(ch,ch[1:]))
            and not any(1 <= a < b <= 4 for a,b in edges)
            and (0,5) not in edges, "minimum cut counterexample")
    n = 6
    lower = [[(i,j) in edges for i in range(j)] for j in range(n)]
    upper = [[(j,i) in edges for i in range(j+1,n)] for j in range(n)]
    def runs(word):
        return sum(value and (i==0 or not word[i-1]) for i,value in enumerate(word))
    total_runs = sum(runs(word) for word in lower+upper)
    incidences = sum(sum((j,i) not in edges and (j,i+1) in edges for j in range(i))
                     + sum((i,j) in edges and (i+1,j) not in edges for j in range(i+2,n))
                     for i in range(n-1))
    require(total_runs == incidences+2*sum((i,i+1) in edges for i in range(n-1)),
            "raw blocker accounting")


if __name__ == "__main__":
    cap_bounds()
    print("PASS  cap halfspaces, deletion bounds, terminal sets and rational counterpoint")
    cap_families()
    for chain in (False,True):
        finite_cap_check(chain)
    print("PASS  bulk normalization and both connected delay-one cap families")
    bulk_windows()
    print("PASS  three ladders, eight additive orders, local defects and period means")
    cut_example()
    print("PASS  six-point cut example and blocker accounting")

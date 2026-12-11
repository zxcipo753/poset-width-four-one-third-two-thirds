"""Standalone exact certificates for 3-semiorder cap inequalities, unit-translation bounds, and radius-five obstructions."""

from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import factorial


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



def positive(value):
    return Alg.coerce(value).interval()[0] > 0


def check_cap():
    poly, qrow = cap_polytope()
    den, _, _ = poly_slacks()
    e = b + g
    for x, y, k in poly.vertices:
        z = affine(den, (x, y, k))
        require(1-x-y < Q(272, 1000) and positive(z-Q(189, 100)),
                "ordinary residual and seam normalizer")
        require(k < Q(4797, 10000)*y, "upper marked suffix ratio")
        require(positive(z-2*(1-x-y+(1+e)*(y-k)))
                and positive(z-2*(1-x-y+(1+d)*(x-k))), "marks last in majority")
    require(bool(poly.vertices), "nonempty seam polytope")

    true_poly = deepcopy(poly)
    limit = Q(48, 100)
    true_poly.clip((0, 1, 0, -1-limit))
    true_poly.clip(upper_row((*qrow[:3], qrow[3]-3*limit)))
    require(not true_poly.vertices, "true terminal mass")
    h = Q(1, 25)
    rare_side = deepcopy(poly)
    rare_side.clip(upper_row(tuple(a-3*v for a, v in zip(qrow, (0, 1-h, 0, -1)))))
    require(bool(rare_side.vertices), "relaxed marked comparison")
    for x, y, k in rare_side.vertices:
        require(1-k/x > Q(241, 1000) and x/k-1 < Q(52, 100)
                and y/k-2 < Q(263, 1000), "deletion-run envelope")
    for prob in (Q(241, 1000), Q(52, 100)):
        lower = min((prob-h)*(1-prob), prob*(1-prob-h))
        require(2*lower-h > Q(263, 1000), "two distinct terminal maxima")
    require(1-Q(4797, 10000)-limit == Q(403, 10000), "y-only terminal mass")

    # Extreme deletion profiles include the unmarked last-letter outcome.
    for x, y, k in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (Q(1, 2),)*3):
        ell = d*x + e*y
        bonus = (b+d)*k
        require(positive(Q(12, 5)-1-ell-bonus), "deletion profile")
        for j, cap in ((2, Q(537, 100)), (3, Q(38, 5))):
            require(positive(cap-(j+1)-j*ell-(j-1)*bonus), "last slots")

    def terminal(l1, l2):
        normalizer = Q(189, 100)
        c3, c2 = Q(38, 5), Q(537, 100)
        w1 = normalizer * Q(2, 3)**l1
        w2 = normalizer * Q(2, 3)**l2
        lower1, lower2 = w1/c3, w2/c2
        return (w1/(4+(c3-4)*(1-lower2)),
                w2/(3+(c2-3)*(1-lower1)))

    for sizes in ((1, 3), (2, 2), (3, 1)):
        require(sum(terminal(*sizes)) > Q(272, 1000), "terminal quartet")
    p1, p2 = terminal(3, 3)
    require(p1 > Q(775, 10000) and p2 > Q(1077, 10000)
            and p1+p2 > Q(185, 1000) and sum(terminal(2, 3)) > Q(2259, 10000),
            "terminal residual and individual floors")
    pmax = Q(136, 1000)
    require(positive(3-(1+2*b+g)), "largest slot weight")
    require(Q(63, 100)-2*pmax*(Q(12, 5)-Q(7, 5)*pmax) > 3*pmax/15,
            "excess above two deletion slots")
    require(Q(189, 100)*Q(5, 12) == Q(63, 80), "rare maximum cutoff")

    poly.clip(upper_row(tuple(a-3*v for a, v in zip(qrow, (0, 1, 0, -1)))))
    require(len(poly.vertices) > 0, "nonempty unique-maximum region")
    for x, y, k in poly.vertices:
        u = 1-x-y
        require(Q(3186, 10000)*k < x-k < Q(12, 25)*k,
                "terminal run mean")
        low_k, low_u = Q(205, 1000), Q(229, 1000)
        require(k > low_k and u > low_u, "product bounds")
        lower = (k-k*k/x + low_k*u+low_u*k-low_k*low_u)/2
        z = affine(den, (x, y, k))
        dy_num = u + (1+d)*(x-k)
        require(positive(z*Q(1, 10)-dy_num+(3+d)*lower),
                "weighted probability of two trailing H letters")
    m = Q(12, 25)
    require(m*m/(1+m) == Q(144, 925), "second terminal letter bound")


def cap_weight(word, x, y):
    e = b+g
    return (1 + d*(word[-1] == x) + e*(word[-1] == y)
            + b*(word[-2:] == (x, y)) + d*(word[-2:] == (y, x)))


def cap_fixture():
    # Natural letters 0=u, 3=z, 4=x, 5=y. The filter of y is u<z.
    x, y, z = 4, 5, 3
    edges = ((0, z), (1, x), (1, y), (2, y))
    def legal(word):
        place = {v: i for i, v in enumerate(word)}
        return all(place[i] < place[j] for i, j in edges if i in place and j in place)
    cap = [w for w in permutations(range(6)) if legal(w)]
    deletion = [w for w in permutations((0, 1, 2, x, y)) if legal(w)]
    count = 0
    for word in deletion:
        weight = cap_weight(word, x, y)
        last = d*(word[-1] == x) + (b+g)*(word[-1] == y)
        bonus = weight-1-last
        loss = Alg.coerce(0)
        for j in range(len(word)+1):
            new = word[:j] + (z,) + word[j:]
            if legal(new):
                actual = cap_weight(new, x, y)
                predicted = (weight if j <= 3 else 1+last if j == 4 else 1)
                require(actual == Alg.coerce(predicted), "insertion weights")
                loss += weight-actual
                count += 1
        require(loss == last+2*bonus, "total endpoint correction")
    require(count == len(cap), "insertion fibers partition cap")
    hwords = [w for w in permutations(range(4)) if legal(w)]
    q_count = 0
    two_mass = Alg.coerce(0)
    for w in hwords:
        a = len(w)-1-w.index(1)
        run = len(w)-1-max(w.index(1), w.index(2))
        q_count += sum(min(a, i) for i in range(1, run+1))
        two_mass += sum((1+a+d+int(i <= a) for i in range(2, run+1)), 0)
    actual_q = sum(w.index(y) < w.index(x) and w[-1] not in (x, y) for w in cap)
    actual_two = sum((cap_weight(w, x, y) for w in cap if w.index(y) < w.index(0)), 0)
    require(q_count == actual_q and two_mass == actual_two, "double insertion counts")

    # Two ordered filter letters shuffled with a four-letter ideal.
    tails = [int(j == 5) + int((i, j) == (4, 5))
             for i in range(6) for j in range(i+1, 6)]
    require(Q(sum(tails), len(tails)) == Q(2, 5)
            and Q(tails.count(2), len(tails)) == Q(1, 15), "minimal mean fixture")
    require(Q(2, 4) > Q(12, 25), "minimality at five H letters")

    # Actual H last masses for a two-chain and three singleton components.
    words = [w for w in permutations(range(5)) if w.index(0) < w.index(1)]
    require([Q(sum(w[-1] == j for w in words), len(words)) for j in range(1, 5)]
            == [Q(2, 5), Q(1, 5), Q(1, 5), Q(1, 5)], "split mass on marked predecessors")


def exp_upper(x, degree=16):
    # For 0 <= x < degree+2 the omitted terms fit in a geometric tail.
    require(0 <= x < degree+2, "exponential tail range")
    partial = sum(x**j / factorial(j) for j in range(degree+1))
    term = x**(degree+1) / factorial(degree+1)
    return partial + term/(1-x/(degree+2))


def analytic_constants():
    e_upper = exp_upper(Q(1))
    e_lower = sum(Q(1, factorial(j)) for j in range(8))
    require(1/e_lower < Q(369, 1000) and e_upper/3 < Q(907, 1000)
            and 10*exp_upper(Q(9, 10)) < 25, "pivot exponential bounds")
    prefactor = 1-6*Q(369, 1000)*Q(907, 1000)**10
    require(prefactor/25**6 > Q(1, 2**31), "six comparisons pin a rank")
    require(exp_upper(Q(12, 11)) < 3, "one-sided exponential rate")
    require(3*sum(Q(5**j, factorial(j)) for j in range(13)) > 400,
            "one-sided rank tail")
    require(sum(66*r for r in (1, 2, 3)) < 400, "displacement tail")
    pair_mass = Q(1)
    total = pair_mass
    for i in range(6):
        pair_mass *= Q(99-i, 100+i)**2
        total += 2*pair_mass
    require(total > 10, "interior hypergeometric atom")
    require(Q(16*3, 400)+Q(2, 10) == Q(8, 25) < Q(1, 3),
            "parity shuffle certificate")


def band_window(h, period, less, start, end, smaller=0):
    """Encode all starting ideals as digits. No count can exceed 4**length."""
    @lru_cache(maxsize=None)
    def steps(phase, state):
        base = phase-bin(state).count("1")
        result = []
        for j in range(h+1):
            if state & (1 << j):
                continue
            if any(not state & (1 << i) and less(base+i, base+j) for i in range(j)):
                continue
            after = state | (1 << j)
            while after & 1:
                after >>= 1
            result.append((j, after))
        require(len(result) <= 4, "width in transfer")
        return result

    def states(rank):
        layer = {0}
        for i in range(rank-2*h, rank):
            layer = {target for state in layer for _, target in steps(i % period, state)}
        return sorted(layer)

    require(start+h < smaller and end-h > smaller+1, "internal query")
    initial = states(start)
    digits = 2*(end-start)+1
    mask = (1 << digits)-1
    paths = {state: (1 << (j*digits), 0) for j, state in enumerate(initial)}
    for i in range(start, end):
        following = {}
        for state, (count, hits) in paths.items():
            base = i-bin(state).count("1")
            pending = base <= smaller and not (state & (1 << (smaller-base)))
            for offset, target in steps(i % period, state):
                n, k = following.get(target, (0, 0))
                hit = pending and base+offset == smaller+1
                following[target] = n+count, k+(count if hit else hits)
        paths = following
    require(sorted(paths) == states(end), "ending ideals")
    low, high = Q(1), Q(0)
    for count, hits in paths.values():
        for _ in initial:
            n, k = count & mask, hits & mask
            require(0 < n and k <= n, "boundary ideals and carry bound")
            ratio = Q(k, n)
            low, high = min(low, ratio), max(high, ratio)
            count >>= digits
            hits >>= digits
        require(count == hits == 0, "final transfer digits")
    return low, high


def local_ladders():
    windows = (
        ((4, 4, 4), Q(83977, 248166), Q(36260, 92177)),
        ((4, 4, 3), Q(7036, 20271), Q(3837, 10442)),
        ((4, 3, 4), Q(7036, 20271), Q(3837, 10442)),
        ((4, 3, 3), Q(43311, 124241), Q(13867, 39637)),
    )
    for pattern, low, high in windows:
        answer = band_window(3, 3, lambda i, j: j-i >= pattern[i % 3], -6, 10, 1)
        require(answer == (low, high) and Q(1, 3) < low <= high < Q(2, 3),
                "radius-five ladder")
    require(band_window(3, 1, lambda i, j: j-i >= 4, -3, 7, 1)[0] == Q(281, 1145),
            "shorter fixed-pair window")
    for old, following, here, next_bit in product((0, 1), repeat=4):
        below = int(old == 1) + int(following == 0)
        above = 1+next_bit-here
        require((below+above == 2) == (next_bit-following == here-old),
                "binary blocker recurrence")


def unit_orders():
    # Exact, small parameter families selected by the proof.
    table = set()
    for a1 in (5, 9, 13, 17, 21):
        for a2 in (6, 10, 14):
            for a3 in (7, 11, 15):
                a = (0, a1, a2, a3)
                if min(a1, a3) > 7 and max(a) > 15:
                    continue
                if all(a[i]+a[j] >= a[(i+j) % 4] for i in range(4) for j in range(4)):
                    table.add((a1, a2, a3))
    smallest_low, largest_high = Q(1), Q(0)
    for params in sorted(table):
        a = (0, *params)
        h = max(a)-4
        def less(i, j):
            gap = j-i
            return gap > 0 and gap >= a[gap % 4]
        s = 4*h+8
        low, high = band_window(h, 1, less, -s, s+2)
        smallest_low, largest_high = min(smallest_low, low), max(largest_high, high)
    require(len(table) == 26 and Q(3647, 10000) < smallest_low <= largest_high < Q(4462, 10000),
            "short additive parameters")
    return len(table), smallest_low, largest_high


def blocker_fixture():
    # One extra private successor past the two heads; the full count sees it.
    edges = {(0, 2), (0, 3), (0, 4), (2, 4)}
    size = 5
    def runs(word):
        return sum(bit and (i == 0 or not word[i-1]) for i, bit in enumerate(word))
    excess = 0
    for j in range(size):
        down = [(i, j) in edges for i in range(j)]
        up = [(j, i) in edges for i in range(j+1, size)]
        excess += max(runs(down)-1, 0) + max(runs(up)-1, 0)
    counts = [
        sum((j, i+1) in edges and (j, i) not in edges for j in range(i))
        + sum((i, j) in edges and (i+1, j) not in edges for j in range(i+2, size))
        for i in range(size-1)
    ]
    minima = sum(all((i, j) not in edges for i in range(j)) for j in range(size))
    maxima = sum(all((j, i) not in edges for i in range(j+1, size)) for j in range(size))
    require(counts[0] == 3 and minima == 2, "all private successors at the root")
    require(excess == minima+maxima-2+sum(counts)
            -2*sum((i, i+1) not in edges for i in range(size-1)), "run identity")


if __name__ == "__main__":
    check_cap()
    cap_fixture()
    analytic_constants()
    print("PASS cap weights, rank cutoff, terminal quartets and unique-filter bounds")
    local_ladders()
    cases, low, high = unit_orders()
    print("PASS four radius-five windows and", cases, "additive boundary certificates")
    print("PASS parity shuffle, rank tails and odd relation cutoff 2400")
    blocker_fixture()
    print("PASS endpoint blocker accounting")

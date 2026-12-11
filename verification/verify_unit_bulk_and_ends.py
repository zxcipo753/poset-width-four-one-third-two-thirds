"""Standalone short exact checks for the third width-four report."""
from fractions import Fraction as Q
from itertools import product, permutations


def require(condition, message):
    if not condition:
        raise ValueError(message)


def steps(state, thresholds):
    """Minimal next elements of four residue chains, in coordinates at the first hole."""
    for i, d in enumerate(state):
        limits = (v + thresholds[(i-j) % 4] for j, v in enumerate(state)
                  if j != i and thresholds[(i-j) % 4] is not None)
        if any(d + 4 > upper for upper in limits):
            continue
        nxt = list(state)
        nxt[i] += 4
        z = min(nxt)
        yield tuple(nxt[(z + j) % 4] - z for j in range(4))


def blocks(state):
    _, a, b, c = (v // 4 for v in state)
    return a + max(0, b - a) + max(0, c - b)


def normalize(v):
    k = max(0, max(v).bit_length() - 76)
    return [max(1, x >> k) for x in v] if k else v


def power_lower(params, rounds):
    flat = (0, 1, 2, 3)
    indices = {flat: 0}
    states = [flat]
    rows = []
    for state in states:
        row = []
        for target in steps(state, (0, *params)):
            if target not in indices:
                indices[target] = len(states)
                states.append(target)
            row.append(indices[target])
        rows.append(row)
    v = [1 << 72] * len(rows)
    for _ in range(rounds):
        image = [sum(v[j] for j in row) for row in rows]
        v = normalize(image)
    return min(Q(sum(v[j] for j in row), x) for row, x in zip(rows, v))


def pressure_upper(middle, level, tilt, rounds):
    """Uniform PF supersolution for all odd thresholds with this even relaxation."""
    possible = [(0, 4*a+1, 4*b+2, 4*c+3)
                for a, b, c in product(range(level+1), repeat=3)]
    states = [s for s in possible if blocks(s) <= level and
              (middle is None or max(abs(s[2]-s[0]), abs(s[3]-s[1])) <= middle)]
    outer = len(states)
    index = {s: i for i, s in enumerate(states)}
    rows = [[index.get(t, outer) for t in steps(s, (0, None, middle, None))]
            for s in states]
    boundary = [i for i, s in enumerate(states) if blocks(s) == level] + [outer]
    p, q = tilt.numerator, tilt.denominator
    scale = q**(level+1)
    weights = [p**blocks(s) * q**(level+1-blocks(s)) for s in states]

    def multiply(v):
        result = [w * sum(v[j] for j in row) for row, w in zip(rows, weights)]
        result.append(4 * p**(level+1) * max(v[j] for j in boundary))
        return result

    v = [1 << 72] * (outer + 1)
    for _ in range(rounds):
        v = normalize(multiply(v))
    return max(Q(y, scale*x) for x, y in zip(v, multiply(v)))


def dual_search(rows, n):
    """Small rational feasibility problem for comparison multipliers (Bland pivots)."""
    m = len(rows) + 1
    data = [tuple(row) + (0,) for row in rows] + [(1,)*n + (1,)]
    table = [list(row[:-1]) + [int(i == j) for j in range(m)] + [row[-1]]
             for i, row in enumerate(data)]
    table.append([-1]*n + [0]*(m+1))
    basis = list(range(n, n+m))
    divisor = 1
    while True:
        entering = next((i for i, v in enumerate(table[-1][:-1]) if v < 0), None)
        if entering is None:
            break
        leaving = None
        for i, row in enumerate(table[:-1]):
            if row[entering] <= 0:
                continue
            if leaving is None:
                leaving = i
                continue
            incumbent = table[leaving]
            diff = row[-1]*incumbent[entering] - incumbent[-1]*row[entering]
            if diff < 0 or (diff == 0 and basis[i] < basis[leaving]):
                leaving = i
        require(leaving is not None, "unbounded multiplier problem")
        base = table[leaving]
        pivot = base[entering]
        for i, row in enumerate(table):
            if i != leaving:
                value = row[entering]
                table[i] = [(pivot*a-value*b)//divisor for a, b in zip(row, base)]
        divisor = pivot
        basis[leaving] = entering
    weights = [table[basis.index(i)][-1] if i in basis else 0 for i in range(n)]
    require(all(w >= 0 for w in weights) and
            all(sum(a*b for a, b in zip(weights, row)) <= 0 for row in rows),
            "invalid comparison certificate")
    return weights


def word_counts(pred, active, pairs):
    """Extension count and orientation counts in a small induced ideal."""
    forward = {0: 1}
    arcs = {}
    for mask in range(active+1):
        if mask not in forward:
            continue
        avail = active ^ mask
        row = []
        while avail:
            x = avail & -avail
            avail -= x
            if pred[x.bit_length()-1] & ~mask == 0:
                target = mask | x
                row.append((x, target))
                forward[target] = forward.get(target, 0) + forward[mask]
        arcs[mask] = row
    backward = {active: 1}
    for mask in reversed(arcs):
        if mask != active:
            backward[mask] = sum(backward[target] for _, target in arcs[mask])
    total = forward[active]
    by_later = {}
    wins = [total if not y & active else 0 for x, y in pairs]
    for i, (x, y) in enumerate(pairs):
        by_later.setdefault(y, []).append((i, x))
    for mask, row in arcs.items():
        for bit, target in row:
            amount = forward[mask] * backward[target]
            for i, x in by_later.get(bit, []):
                if x & mask:
                    wins[i] += amount
    return [3*v-2*total for v in wins]


def ideal_rows(pred, k):
    m = len(pred)
    pairs = [(1<<i, 1<<j) for i in range(k) for j in range(i+1, m)
             if not pred[j] & (1<<i)]
    rows = []
    for s in range(1 << (m-k)):
        active = (s << k) + (1 << k)-1
        if all(not (active & (1<<i)) or not v & ~active for i, v in enumerate(pred)):
            rows.append(tuple(word_counts(pred, active, pairs)))
    return pairs, sorted(set(rows))


def relabel(pred, order):
    return tuple(sum(1 << k for k, old in enumerate(order) if pred[v] & (1 << old))
                 for v in order)


def prefix_children(pred, k):
    """Extend a prefix, recording every vertex that misses a prefix predecessor."""
    n = len(pred)
    prefix = (1 << k)-1
    past = 1 << (k-1)
    for v in range(k, n+1):
        work = pred if v < n else pred + (prefix,)
        if work[v] & ~prefix:
            continue
        other = tuple(i for i in range(k, len(work)) if i != v)
        new_bit = 1 << v
        lo = bin(work[v] & ~(work[k-1] | past)).count("1")
        up = sum(bool(work[i] & past) and not work[i] & new_bit for i in other)
        new_count = (0 if work[v] & past else 2) - lo - up
        if new_count < 0:
            continue
        order = (*range(k), v, *other)
        base = relabel(work, order)
        out = len(base)
        options = []
        for mask in range(1 << len(other)):
            above = prefix | (mask << (k+1))
            if all(not above & (1<<i) or not parent & ~above for i, parent in enumerate(base)):
                options.append(above)
        def append(part, left):
            if not left:
                yield part
                return
            for subset in range(1 << (len(part)-out)):
                for above in options:
                    parents = above | (subset << out)
                    if all(not parents & (1<<i) or not lower & ~parents
                           for i, lower in enumerate(part)):
                        yield from append(part+(parents,), left-1)
        for child in append(base, new_count):
            yield child


def structural_exclusion(pred, k):
    from itertools import combinations
    for anti in combinations(range(len(pred)), 5):
        if all(not pred[j] & (1 << i) for i, j in combinations(anti, 2)):
            return True
    up = [sum(1 << j for j, ds in enumerate(pred) if ds & (1 << i))
          for i in range(k)]

    def chain(mask):
        members = [j for j in range(len(pred)) if mask & (1 << j)]
        return all(pred[j] & (1 << i) for i, j in zip(members, members[1:]))

    for i, j in combinations(range(k), 2):
        if pred[j] & (1 << i):
            continue
        below, above = pred[j] & ~pred[i], up[i] & ~up[j]
        if (not below and chain(above)) or (not above and chain(below)):
            return True
    return False


def canonical(pred, k):
    groups = {}
    prefix = (1 << k)-1
    for j in range(k, len(pred)):
        key = (bin(pred[j]).count("1"), pred[j] & prefix)
        groups.setdefault(key, []).append(j)
    options = [permutations(group) for _, group in sorted(groups.items())]
    return min(relabel(pred, (*range(k), *(v for group in arrangement for v in group)))
               for arrangement in product(*options))


def initial_heads(private_size, heads):
    if private_size == 2:
        base_orders = [(0, 0, 1, 1)]
    elif heads == 3:
        base_orders = [(0, 0, 1, 1, 1)]
    else:
        base_orders = [(0, 0, 1, 1, extra) for extra in (5, 9, 13)]
    states = set()
    for base in base_orders:
        for down in range(1 << len(base)):
            if down & 2 and not down & 4 and all(
                    not down & (1 << i) or not parent & ~down for i, parent in enumerate(base)):
                states.add(canonical(base+(down,), 3))
    return states


def end_check(private_size, heads, max_prefix):
    current = initial_heads(private_size, heads)
    table = []
    for k in range(3, max_prefix):
        children = {canonical(c, k+1) for p in current for c in prefix_children(p, k)}
        current = set()
        for pred in sorted(children):
            if structural_exclusion(pred, k+1):
                continue
            pairs, rows = ideal_rows(pred, k+1)
            if not any(dual_search(rows, len(pairs))):
                current.add(pred)
        table.append((len(children), len(current)))
        if not current:
            break
    require(not current, "surviving ordinary root prefix")
    return table


def unit_checks():
    q = Q(22209, 100000)
    require((1+q)**6 < 15*q and 3 > Q(6, 5)**6, "rank-gap hazard")
    require(1/(3*q) < Q(1501, 1000), "mean number of blocks")
    balance = Q(1673, 5000)
    hazard = 5*balance/8
    require(1/balance > Q(6, 5)**6 and balance*(1+hazard)**6 < 5*hazard,
            "uniform balance margin")
    eta = Q(1, 2**14)
    require(balance*((1-eta)/(1+eta))**2 > Q(1,3) and Q(4,11) > balance,
            "all-boundary padding margin")
    records = [(6, 6, Q(31, 32), 3009448, 3167614),
               (10, 10, Q(15, 16), 3157375, 3509605),
               (None, 14, Q(8, 9), 2995458, 3635143)]
    for relaxation, middle, tilt, upper, lower in records:
        require(pressure_upper(relaxation, 11, tilt, 60) <= Q(upper, 10**6),
                "pressure supersolution")
        require(power_lower((17, middle, 15), 60) >= Q(lower, 10**6),
                "ordinary subsystem lower bound")
        require(Q(upper, lower)**5 < tilt**8, "strict pressure separation")

    # Independent finite transfer: derive the emitted residue directly from each
    # of four possible updates, retaining parallel labeled edges.
    count = largest = 0
    boundary = {}
    for a in range(5, 40, 4):
        for c in range(7, 40, 4):
            if min(a, c) >= 15:
                continue
            for b in range(6, 2*min(a, c)+1, 4):
                if abs(a-c) > b:
                    continue
                threshold = (0, a, b, c)
                flat = (0, 1, 2, 3)
                states = [flat]
                ids = {flat: 0}
                rows = []
                for state in states:
                    row = []
                    for i in range(4):
                        moved = list(state)
                        moved[i] += 4
                        if any(moved[j]-moved[k] > threshold[(j-k) % 4]
                               for j in range(4) for k in range(4)):
                            continue
                        z = min(moved)
                        target = tuple(moved[(z+j) % 4]-z for j in range(4))
                        if target not in ids:
                            ids[target] = len(states)
                            states.append(target)
                        hit = state[i]-1 >= state[(i-1) % 4]
                        row.append((ids[target], 15**3 if hit else 16**3))
                    rows.append(row)
                v = w = [1 << 72]*len(rows)
                for step in range(1, 65):
                    nv = [sum(v[j] for j, _ in row) for row in rows]
                    nw = [sum(scale*w[j] for j, scale in row) for row in rows]
                    if step in (8, 16, 24, 32, 48, 64):
                        low = min(Q(y, x) for x, y in zip(v, nv))
                        high = max(Q(y, x) for x, y in zip(w, nw))
                        if 75000*high < 74981*15*16**2*low:
                            break
                    v, w = normalize(nv), normalize(nw)
                else:
                    raise ValueError(f"uncertified triple {(a,b,c)}")
                if max(a,b,c) < 13 or (a,b,c) == (13,10,7):
                    boundary[a,b,c] = small_boundary((a,b,c), states, rows)
                count += 1
                largest = max(largest, len(states))
    require(len(boundary) == 9 and Q(364867,10**6) < boundary[5,6,7][0] <=
            boundary[5,6,7][1] < Q(364868,10**6), "smallest bulk rounding")
    require(Q(394211,10**6) < boundary[9,10,7][0] <= boundary[9,10,7][1] < Q(394214,10**6)
            and Q(393443,10**6) < boundary[13,10,7][0] <= boundary[13,10,7][1] < Q(393457,10**6),
            "strictly decreasing relaxation")
    for p, (_, hi) in boundary.items():
        for q, (lo, _) in boundary.items():
            if max(q) < 13 and p != q and all(a <= b for a,b in zip(p,q)):
                require(hi < lo, "minimality of the coordinate-monotonicity failure")
    require((count, largest) == (75, 140), "full small window")


def small_boundary(params, states, rows):
    # For these nine small shapes, identify each edge by the emitted absolute
    # label relative to the first hole. Keep a separate path count per boundary.
    thresholds = (0, *params)
    offsets = []
    for state in states:
        allowed = [d for i, d in enumerate(state) if all(
            d+4 <= v+thresholds[(i-j)%4] for j,v in enumerate(state) if i != j)]
        offsets.append(allowed)
    skips = [sum(d//4 for d in state) for state in states]
    h = max(max(s) for s in states)
    width = h+46
    low, high = Q(1), Q(0)
    for start in range(len(states)):
        totals = [0]*len(states)
        wins = [0]*len(states)
        totals[start] = 1
        for rank in range(-width, width+2):
            nt, nw = [0]*len(states), [0]*len(states)
            for i, row in enumerate(rows):
                base = rank-skips[i]
                for (j, scale), offset in zip(row, offsets[i]):
                    nt[j] += totals[i]
                    nw[j] += totals[i] if base+offset == 1 and scale == 15**3 else wins[i]
            totals, wins = nt, nw
        require(all(totals), "boundary reachability")
        values = [Q(a,b) for a,b in zip(wins,totals)]
        low, high = min(low,min(values)), max(high,max(values))
    return low, high


def det(matrix):
    x, y, z = matrix
    return (x[0]*(y[1]*z[2]-y[2]*z[1]) - x[1]*(y[0]*z[2]-y[2]*z[0])
            + x[2]*(y[0]*z[1]-y[1]*z[0]))


def empty_cube(extra_rows):
    """A nonempty bounded three-dimensional polyhedron has a triple-plane vertex."""
    from itertools import combinations
    from math import lcm
    cube = [(0, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 0),
            (1, 0, -1, 0), (0, 0, 0, 1), (1, 0, 0, -1)]
    rows = cube[:]
    for row in extra_rows:
        multiple = lcm(*(a.denominator for a in row))
        rows.append(tuple(int(a*multiple) for a in row))
    for three in combinations(rows, 3):
        denom = det([r[1:] for r in three])
        if not denom:
            continue
        nums = [det([tuple(-r[0] if j == col else r[1+j] for j in range(3))
                     for r in three]) for col in range(3)]
        if all((r[0]*denom + sum(a*b for a, b in zip(r[1:], nums)))*denom >= 0
               for r in rows):
            return False
    return True


def cap_trade():
    # Interval arithmetic for the four outward affine rows.
    class Interval:
        def __init__(self, lo, hi=None):
            self.lo = lo
            self.hi = lo if hi is None else hi

        def __add__(self, other):
            if not isinstance(other, Interval):
                other = Interval(other)
            return Interval(self.lo+other.lo, self.hi+other.hi)

        __radd__ = __add__

        def __neg__(self):
            return Interval(-self.hi, -self.lo)

        def __sub__(self, other):
            return self + (-other)

        def __rsub__(self, other):
            return other + (-self)

        def __mul__(self, other):
            if not isinstance(other, Interval):
                other = Interval(other)
            values = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
            return Interval(min(values), max(values))

        __rmul__ = __mul__

    lo = Q(4580046149505443, 10**16)
    hi = lo+Q(1, 10**16)
    def quartic(z):
        return z**4+3*z**3+z*z+z-1

    require(quartic(lo) < 0 < quartic(hi), "root isolation")
    t = Interval(lo, hi)
    b = t+t*t
    g = 2*t*t+t*t*t
    e = b+g
    den = (1, t, e, b+t)
    early = t*t*t*(1+2*t)
    nums = [(0, 0, b+t*t, b+t), (t*b+t*t*t, 0, g, 0),
            (t*t*t*(3+3*t), early, early, 2*early), (0, 2+t, 0, t-1)]
    rows = [(10000000000, 4580046150, -14492390956, -22515549144),
            (-2057535790, 4580046150, -3634496993, 11257774573),
            (-2606977283, -942360887, 6311434094, 212960499),
            (10000000000, -69160092299, 11833841131, 27517636124)]
    scale = 10**10
    for num, row in zip(nums, rows):
        for normalizer, inversion, coeff in zip(den, num, row):
            value = Interval(0)+normalizer-3*inversion
            require(scale*value.hi <= coeff, "outward seam halfspace")
    minors = []
    for i in range(4):
        rest = rows[:i]+rows[i+1:]
        matrix = [r[1:] for r in rest]
        determinant = det(matrix)
        minors.append((-1)**i * determinant)
        v = [Q(det([tuple(-r[0] if j == col else r[1+j] for j in range(3))
                        for r in rest]), determinant) for col in range(3)]
        x, y, k = v
        slack = rows[-1][0] + sum(a*b for a, b in zip(rows[-1][1:], v))
        require(k > 0 and slack >= 0 and x-k+Q(19, 32)*slack/(3*scale) < Q(12, 25)*k,
                "two-maximum trade at vertex")
    require(all(m*minors[0] > 0 for m in minors), "bounded tetrahedron")
    # Removing the substitution q = X-k from the fourth row gives the
    # ordinary cap comparison at q=0. Next impose q >= t_low*k.
    cap_row = list(rows[-1])
    cap_row[1] += 3*scale
    cap_row[3] -= 3*scale
    require(1+hi*Q(3652,10000)+e.hi*Q(4782,10000)
            < (Q(21,2)-b.hi-hi)*Q(1861,10000), "Z/k upper bound")
    require(3+2*lo+2*e.lo+b.lo > Q(694,100) and
            8+3*lo+3*e.lo+b.lo > Q(135,10), "flag weights")
    endpoints = (30,33,35,37,39,41,42,43,44,45,46,47,51,74,96)
    for l, h in zip(endpoints, endpoints[1:]):
        t_low, t_high = Q(l,200), Q(h,200)
        b_high = Q(67,200)*Q(21,2)/(Q(694,100)+Q(135,10)*t_low)
        a_low = max(0, 1-t_high-b_high)
        mu_low = 1-b_high+2*a_low*t_low
        cut = (*cap_row[:3], cap_row[3]-3*scale*t_low)
        require(empty_cube([*rows[:3],cut,(0,1,0,-1-mu_low),(0,0,-a_low,1),
                            (t_high-1,1,1,0)]), "private maximum orientation")
    z = Q(39, 100)
    require(z+Q(19, 32)*z*z > Q(12, 25), "filter size cutoff")
    require(15*Q(1000, 2718)*Q(2719, 3000)**20 < Q(4, 5) and
            5*60**15 < 2**91, "joint rank probability")
    mu_hi = Q(12,25)-Q(19,32)*Q(3,25)
    require(mu_hi**2/(1+mu_hi) < Q(3,25) and
            Q(3,25)*((3+hi)*Q(2179,10000)+Q(4782,10000)) < Q(2,25)*Q(189,100)
            and Q(144,925)*Q(2179,10000)*(2+hi) < Q(9,200)*Q(189,100),
            "two-letter filter probability improvements")
    # Taylor brackets for the occurrence of the exponential constant in the proof.
    from math import factorial
    partial = sum(Q(1, factorial(i)) for i in range(10))
    require(Q(2718, 1000) < partial < partial+Q(11, 10*factorial(10)) < Q(2719, 1000),
            "exponential constant")


def cap_fixtures():
    # Use formal coordinates for the four extra word bonuses: equality here is
    # stronger than equality at the quartic root.
    def features(word):
        return (1, int(word[-1]=='x'), int(word[-1]=='y'),
                int(word[-2:]==('x','y')), int(word[-2:]==('y','x')))

    def add(dst, values, scale=1):
        for i, x in enumerate(values):
            dst[i] += scale*x

    def legal(word, edges):
        rank = {v: i for i, v in enumerate(word)}
        return all(rank[a] < rank[b] for a, b in edges if a in rank and b in rank)

    for double in (False, True):
        # v=v_x, w=v_y, a=z_1, b=z_2. l is an outside predecessor of b.
        edges = [('l','b'),('l','v'),('v','x'),('w','y')]
        if double:
            edges.append(('v','y'))
        cap = [w for w in permutations('labvwxy') if legal(w, edges)]
        hwords = [w for w in permutations('labvw') if legal(w, edges)]
        # All F fibers must have constant weight. On one stratum b is forced late.
        fibers = {}
        for w in cap:
            slots = tuple(i for i, a in enumerate(w) if a in 'ab')
            outside = tuple(a for a in w if a not in 'ab')
            group = fibers.setdefault((slots, outside), set())
            group.add(features(w))
        require(all(len(g)==1 for g in fibers.values()), "constant filter weight")
        restricted = [w for w in cap if w[1]=='l' and {w[0],w[2]}=={'a','b'}]
        require(restricted and all(w[0]=='a' for w in restricted), "binding outside release")
        qcount = 0
        prediction = [[0]*5 for _ in range(3)]
        for h in hwords:
            A = len(h)-1-h.index('v')
            B = len(h)-1-(max(h.index('v'),h.index('w')) if double else h.index('w'))
            K = min(A,B)
            qcount += B*K-K*(K-1)//2
            if double:
                continue
            if h.index('v') < h.index('w'):
                add(prediction[0], ((1+A)*(1+B)+1+K,1+B,1+A,1,1))
            i = max(0, A-(len(h)-1-h.index('w')))
            j = max(0, B-(len(h)-1-h.index('v')))
            add(prediction[1], (1+B,0,1,0,0), i)
            add(prediction[2], (1+A,1,0,0,0), j)
        require(qcount==sum(w.index('y')<w.index('x') and w[-1] not in 'xy' for w in cap),
                "ordered suffix moment")
        if not double:
            for pair, result in zip((('v','w'),('x','w'),('y','v')), prediction):
                actual = [0]*5
                for w in cap:
                    if w.index(pair[0]) < w.index(pair[1]):
                        add(actual,features(w))
                require(actual==result, "weighted comparison at the induced two chains")


    # The comparable and incomparable choices for u versus x give the two
    # versions of the exact terminal uz formulas.
    for below_x in (True, False):
        edges = [('u','z'), ('v','x'), ('v','y'), ('w','y'), ('l','x'), ('l','y')]
        if below_x:
            edges.append(('u','x'))
        hwords = [w for w in permutations('uzvwl') if legal(w, edges)]
        cap = [w for w in permutations('uzvwlxy') if legal(w, edges)]
        excess = trailing = 0
        y_before_u = [0]*5
        for word in hwords:
            run_y = len(word)-1-max(word.index(a) for a in 'vwl')
            trailing += run_y
            if word[-2:] == ('u','z'):
                excess += int(not below_x)
                run_x = len(word)-1-max(word.index(a) for a in ('vlu' if below_x else 'vl'))
                add(y_before_u, (1+run_x+int(run_x >= 2),1,0,0,0))
        require(trailing+excess ==
                sum(w.index('y') < w.index('x') and w[-1] not in 'xy' for w in cap),
                "terminal pair insertion identity")
        actual = [0]*5
        for word in cap:
            require(features(word) == features(tuple(a for a in word if a != 'u')),
                    "unmarked nonmaximal insertion is uniform")
            if word.index('y') < word.index('u'):
                add(actual,features(word))
        require(y_before_u == actual, "weighted y before penultimate filter member")


def release_fixture():
    filter_letters = 'abc'
    edges = (('a','c'), ('l','b'), ('m','c'), ('l','x'), ('m','y'))
    fibers = {}
    for word in permutations('abclmxy'):
        rank = {v:i+1 for i,v in enumerate(word)}
        if any(rank[a] >= rank[b] for a,b in edges):
            continue
        slots = tuple(i+1 for i,v in enumerate(word) if v in filter_letters)
        outside = tuple((v,rank[v]) for v in word if v not in filter_letters)
        eta = tuple(v for v in word if v in 'ab')
        fibers.setdefault((slots,outside,eta),[]).append(rank)
    for (slots,outside,eta), words in fibers.items():
        ranks = dict(outside)
        releases = {'a':0,'b':ranks['l'],'c':ranks['m']}
        lower = max(eta.index('a')+1, sum(s <= releases['c'] for s in slots))
        upper = min([len(eta)]+[i for i,v in enumerate(eta) if slots[i] <= releases[v]])
        require(all(slots[i+1] > releases[v] for i,v in enumerate(eta)),
                "legal shifted release")
        require(sorted(slots.index(w['c']) for w in words) == list(range(lower,upper+1)),
                "complete re-insertion interval")
        for v in 'ablmxy':
            h = eta.index(v)+1 if v in eta else sum(s < ranks[v] for s in slots)
            require(sum(w['c'] < w[v] for w in words) == min(len(words),max(0,h-lower)),
                    "signed neighbor slot counts")


def main():
    unit_checks()
    print("PASS unit translation, three pressure bounds and all 75 remaining triples")
    cap_trade()
    cap_fixtures()
    release_fixture()
    print("PASS cap releases, signed seam comparisons, filter trade and rank floor")
    expected = (((18,3),(11,2),(24,4),(42,1),(12,0)),
                ((53,9),(35,2),(19,0)), ((68,5),(162,2),(40,0)))
    for case, counts in zip(((2,2,8),(3,2,6),(3,3,6)), expected):
        require(tuple(end_check(*case)) == counts, "ordinary end coverage")
    print("PASS finite ends, both two-head shapes and the three-head shape")


if __name__ == "__main__":
    main()

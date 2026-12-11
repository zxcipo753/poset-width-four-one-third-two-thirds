"""Standalone integer and rational certificates for proof_global_bridge.md."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, gcd
from collections import Counter, deque


def require(condition, message):
    if not condition:
        raise ValueError(message)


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


def relabel(pred, order):
    n=len(pred)
    if len(order)==n and all(i==v for i,v in enumerate(order)):
        return pred
    bits=[0]*n
    for i,v in enumerate(order):
        bits[v]=1<<i
    table={0:0}
    def conv(mask):
        if mask not in table:
            t=mask&-mask
            table[mask]=bits[t.bit_length()-1] | conv(mask-t)
        return table[mask]
    return tuple(conv(pred[v]) for v in order)

def prefix_children(pred, k, surplus):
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
        new_count = (0 if work[v] & past else 2) + surplus - lo - up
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


def structural_exclusion(pred,k):
    full=(1<<len(pred))-1
    up=[0]*len(pred)
    for j,p in enumerate(pred):
        while p:
            t=p&-p
            up[t.bit_length()-1]|=1<<j
            p-=t
    def chain(s):
        while s:
            t=s&-s
            s-=t
            if s & ~up[t.bit_length()-1]:
                return False
        return True
    for j in range(1,k):
        for i in range(j):
            if not (pred[j]>>i)&1:
                lo=pred[j]&~pred[i]
                hi=up[i]&~up[j]
                if (not lo and chain(hi)) or (not hi and chain(lo)):
                    return True
    def five(mask,need):
        while mask:
            if mask.bit_length()<need or bin(mask).count('1')<need:return False
            t=mask&-mask
            mask-=t
            if need==1 or five(mask&~up[t.bit_length()-1],need-1):return True
        return False
    return five(full,5)

def canonical(pred, k):
    groups = {}
    prefix = (1 << k)-1
    for j in range(k, len(pred)):
        key = (bin(pred[j]).count("1"), pred[j] & prefix)
        groups.setdefault(key, []).append(j)
    options = [permutations(group) for _, group in sorted(groups.items())]
    return min(relabel(pred, (*range(k), *(v for group in arrangement for v in group)))
               for arrangement in product(*options))



def extension_rows(pred, required, pairs, by_ideal=False):
    """Compute all ideal counts and comparison numerators with packed integer digits.
    Return majority slacks. Every tested pair has at least one required endpoint.
    """
    n = len(pred)
    bits = factorial(n).bit_length() + 1
    digit = (1 << bits) - 1
    increments = [[] for _ in pred]
    for col, (early, late) in enumerate(pairs):
        require(required & ((1 << early) | (1 << late)), "unanchored pair")
        increments[early].append((1 << late, 1 << (bits * col)))
    rows = set()
    raw = {}
    layer = {0: (1, 0)}
    for _ in range(n + 1):
        following = {}
        for mask, (count, packed) in layer.items():
            if mask & required == required:
                row = []
                wins = packed
                for early, late in pairs:
                    reverse = (wins & digit) if mask & (1 << early) else count
                    row.append(count - 3 * reverse)
                    wins >>= bits
                if by_ideal:
                    raw[mask] = tuple(row)
                common = 0
                for v in row:
                    common = gcd(v, common)
                rows.add(tuple(v // (common or 1) for v in row))
            for j, parent in enumerate(pred):
                bit = 1 << j
                if (mask & bit) or (parent & ~mask):
                    continue
                target = mask | bit
                a, b = following.get(target, (0, 0))
                add = sum(col for late, col in increments[j] if mask & late)
                following[target] = a + count, b + packed + count * add
        layer = following
    return raw if by_ideal else sorted(rows)


def comparison_exclusion(pred, k, anchors=None):
    if anchors is None:
        anchors = (1 << k) - 1
    pairs = [(i, j) for i in range(k) for j in range(i+1, len(pred))
             if not pred[j] & (1 << i) and anchors & ((1 << i) | (1 << j))]
    rows = extension_rows(pred, anchors, pairs)
    if not pairs:
        return False
    if any(max(col) <= 0 for col in zip(*rows)):
        return True
    return any(dual_search(rows, len(pairs)))


def privbases(private,heads):
    seq={(0,0)+(1,)*heads}
    for h in range(heads,private):
        seq={base+(1|(sub<<2),) for base in seq for sub in range(1,1<<h)
             if all(not (sub<<2)&(1<<j) or not d&~(1|(sub<<2)) for j,d in enumerate(base))}
    return sorted(seq)

def third_cases(private, heads, budget):
    """Third label with its predecessors listed first; w-only uses special anchors."""
    bases = privbases(private, heads)
    all_starts = set()
    for base in bases:
        # The third letter is a b-only head, above both minima, or w-only.
        for kind in ('head', 'both', 'w'):
            for surplus in range(budget+1):
                if kind == 'head':
                    start = base
                    extra_count = 1 + surplus
                else:
                    start = (0, 0, 3 if kind == 'both' else 2) + tuple(
                        (v & 3) | ((v & ~3) << 1) for v in base[2:])
                    extra_count = surplus - int(kind == 'both')
                if extra_count < 0:
                    continue
                def complete(part, left):
                    if not left:
                        yield canonical(part, 3)
                        return
                    for down in range(2, 1 << len(part)):
                        if down & 2 and not down & 4 and all(
                            not down & (1 << j) or not parents & ~down
                            for j, parents in enumerate(part)):
                            yield from complete(part+(down,), left-1)
                for pred in complete(start, extra_count):
                    all_starts.add((surplus, kind, pred))
    return sorted(all_starts)


def end_layers(private, heads, budget, max_prefix, verbose=False):
    current = set()
    wild = []
    for spent, kind, pred in third_cases(private, heads, budget):
        if kind == 'w':
            if not comparison_exclusion(pred, 3, 6):
                wild.append((spent, pred))
        elif not structural_exclusion(pred, 3) and not comparison_exclusion(pred, 3):
            current.add((spent, pred))
    table = []
    if verbose:
        print("starts", len(current), "w-only", wild, flush=True)
    for k in range(3, max_prefix):
        children = {(spent + extra, canonical(child, k+1))
                    for spent, pred in current for extra in range(budget-spent+1)
                    for child in prefix_children(pred, k, extra)}
        current = set()
        for spent, pred in sorted(children):
            if not structural_exclusion(pred, k+1) and not comparison_exclusion(pred, k+1):
                current.add((spent, pred))
        table.append((len(children), len(current)))
        if verbose:
            print(k+1, table[-1], flush=True)
        if not current:
            break
    return table, sorted(current), wild

class Band:
    """Rank layers indexed by the first missing label and its occupied offsets."""
    def __init__(self, h, less, period=None):
        self.h = h
        self.less = less
        self.period = period
        self.steps = lru_cache(None)(self._steps)
        self.parents = lru_cache(None)(self._parents)
        self.layers = {}

    def phase(self, rank):
        return rank % self.period if self.period else rank

    def _parents(self, base):
        return [sum(1 << i for i in range(j) if self.less(base+i,base+j))
                for j in range(self.h+1)]

    def _steps(self, phase, state):
        base = phase - bin(state).count('1')
        result = []
        for j, parents in enumerate(self.parents(self.phase(base))):
            if state & (1 << j) or parents & ~state:
                continue
            updated = state | (1 << j)
            while updated & 1:
                updated >>= 1
            result.append((j, updated))
        require(len(result) <= 4, "width in rank transfer")
        return tuple(result)

    def states(self, rank):
        phase = self.phase(rank)
        if phase in self.layers:
            return self.layers[phase]
        layer = {0}
        for i in range(rank-2*self.h, rank):
            layer = {t for s in layer for _, t in self.steps(self.phase(i), s)}
        self.layers[phase] = sorted(layer)
        return self.layers[phase]

    def bridges(self, start, end, pairs):
        """Counts of reverse comparisons for every legal pair of endpoint ideals."""
        initial = self.states(start)
        digits = 2*(end-start)+1
        mask = (1 << digits)-1
        paths = {s: (1 << (j*digits),) + (0,)*len(pairs) for j, s in enumerate(initial)}
        for s in initial:
            base = start - bin(s).count('1')
            for a, b in pairs:
                require(all(i >= base and not s & (1 << (i-base)) for i in (a,b)),
                        "target already emitted")
        for k in range(start, end):
            nxt = {}
            for s, v in paths.items():
                base = k - bin(s).count('1')
                for offset, target in self.steps(self.phase(k), s):
                    old = nxt.setdefault(target, [0]*len(v))
                    old[0] += v[0]
                    for col, (a,b) in enumerate(pairs,1):
                        event = base+offset == b and a >= base and not s & (1 << (a-base))
                        old[col] += v[0] if event else v[col]
            paths = nxt
        require(sorted(paths) == self.states(end), "final state coverage")
        result = []
        for s, v in sorted(paths.items()):
            base = end-bin(s).count('1')
            for a, b in pairs:
                require(all(i < base or s & (1 << (i-base)) for i in (a,b)),
                        "target still pending")
            for j, first in enumerate(initial):
                row = tuple((entry >> (digits*j)) & mask for entry in v)
                if row[0]:
                    require(all(amount <= row[0] for amount in row[1:]), "bridge mass")
                    result.append((first,s,row))
            require(all(entry >> (digits*len(initial)) == 0 for entry in v), "packed overflow")
        return result


def periodic_rules(period, h):
    """Gap masks at span h. Force all compositions in increasing length order."""
    def extend(t, rows):
        if t > h:
            yield tuple(rows)
            return
        optional = [i for i in range(period) if all(
            rows[i] & (1 << a) or rows[(i+a) % period] & (1 << (t-a))
            for a in range(1,t))]
        for bits in range(1 << len(optional)):
            updated = rows[:]
            for j, i in enumerate(optional):
                if bits & (1 << j):
                    updated[i] |= 1 << t
            yield from extend(t+1, updated)
    yield from extend(1, [0]*period)


def band_width(rows):
    """Maximum antichain. Every nonempty antichain starts at some phase."""
    p = len(rows)
    def clique(i, candidates):
        best = 0
        while candidates:
            bit = candidates & -candidates
            candidates -= bit
            d = bit.bit_length()-1
            best = max(best, 1+clique(i, candidates & (rows[(i+d) % p] << d)))
        return best
    return max(1+clique(i, row) for i,row in enumerate(rows))


def two_width(rows):
    def first(parity, start):
        d = start
        while rows[parity] & (1 << d):
            d += 2
        return d
    even = [first(i,2)//2 for i in range(2)]
    odd = [first(i,1) for i in range(2)]
    return min(sum(even),sum(odd)//2)


def periodic_balanced(rows, h, pads):
    p = len(rows)
    band = Band(h, lambda i,j: j>i and not rows[i % p] & (1 << (j-i)), p)
    pairs = [(i, i+d) for d in range(1,h+1) for i in range(p) if rows[i] & (1 << d)]
    for pad in pads:
        for a,b in pairs:
            result = band.bridges(a-h-pad, b+h+1+pad, [(a,b)])
            if all(n <= 3*w <= 2*n for _,_,(n,w) in result):
                return pad, (a,b)
    return None

def slot_exclusion(pred, k, n):
    """Lower bound on the chance that a later incomparable letter y precedes x."""
    if len(pred) > n:
        return True
    for x in range(k):
        for y in range(x+1, len(pred)):
            if (pred[y] & (1 << x)) or pred[y] & ~pred[x]:
                continue
            before = sum(1 for i in range(x+1) if
                         (i == x or pred[x] & (1 << i)) and
                         pred[y] & ~pred[i] == 0 and not pred[y] & (1 << i))
            after = n-1-bin(pred[x]).count('1')-sum(bool(d & (1 << y)) for d in pred)
            if 2*before >= after:
                return True
    return False

def natural_posets(size):
    """Transitive predecessor lists on a fixed naturally ordered interval."""
    def grow(pred):
        if len(pred) == size:
            yield pred
            return
        for down in range(1 << len(pred)):
            if all(not down & (1 << i) or not p & ~down for i,p in enumerate(pred)):
                yield from grow(pred+(down,))
    yield from grow(())


def island_order(step, pred):
    size = len(pred)
    def less(i,j):
        if 0 <= i < j < size:
            return bool(pred[j] & (1 << i))
        return j-i >= step
    return less


def island_width(step, pred):
    less = island_order(step,pred)
    size = len(pred)
    labels = range(1-step,size+step-1)
    # Any missing comparison of span at least step is inside the core.
    for i,j in combinations(range(size),2):
        if not less(i,j) and any(less(i,t) and less(t,j) for t in range(i+1,j)):
            return 0
    # Outside missing edges have length < step, and no shorter exterior edge
    # can occur as a factor of a new transitivity violation.
    def anti(size_a):
        return any(all(not less(i,j) for i,j in combinations(a,2))
                   for a in combinations(labels,size_a))
    return 5 if anti(5) else 4 if anti(4) else step


def find_island_pair(step,pred,pads=(3,10,22)):
    size = len(pred)
    less = island_order(step,pred)
    h = max(step-1,size-1)
    band = Band(h,less)
    pairs = [(i,i+d) for d in range(1,h+1) for i in range(-1,size)
             if not less(i,i+d)]
    for pad in pads:
        for pair in pairs:
            a,b=pair
            result=band.bridges(a-h-pad,b+h+1+pad,[pair])
            if all(n < 3*w < 2*n for _,_,(n,w) in result):
                return pad,pair
    return None

def deadline_exclusion(pred, k, n):
    """Condition on a complete word of all omitted vertices and scan its deadlines."""
    m = n-len(pred)
    require(m > 0, "positive omitted word length")
    pairs = [(i,j) for i in range(k) for j in range(i+1,len(pred)) if not pred[j] & (1<<i)]
    prefix = (1<<k)-1
    raw = extension_rows(pred, prefix, pairs, by_ideal=True)
    base = {mask >> k: row for mask, row in raw.items()}
    ideals = sorted(base)
    lower = [v >> k for v in pred[k:]]
    next_ideals = {s: [s | (1 << i) for i,p in enumerate(lower) if not (s & (1 << i) or p & ~s)]
                   for s in ideals}
    full = (1 << len(lower))-1
    last = {}
    for s in reversed(ideals):
        last[s] = 1 if s == full else sum(last[t] for t in next_ideals[s])
    profiles = set()

    def recurse(level, maximum, v):
        for needed in ideals:
            if needed & ~maximum:
                continue
            if level == m:
                profiles.add(tuple(0 if needed & ~s else v[s] for s in ideals))
            else:
                nxt = {}
                for s in reversed(ideals):
                    nxt[s] = (0 if needed & ~s else v[s]) + sum(nxt[t] for t in next_ideals[s])
                recurse(level+1, needed, nxt)

    recurse(1, full, last)
    sparse = [tuple((s, coefficient) for s, coefficient in zip(ideals, v) if coefficient)
              for v in sorted(profiles)]
    active = []
    while True:
        weights = dual_search(active, len(pairs))
        if not any(weights):
            return False
        cost = {s: sum(a*b for a,b in zip(weights, row)) for s,row in base.items()}
        values = [sum(c*cost[s] for s,c in profile) for profile in sparse]
        worst = max(values)
        if worst <= 0:
            return True
        profile = sparse[values.index(worst)]
        row = tuple(sum(c*base[s][i] for s,c in profile) for i in range(len(pairs)))
        common = 0
        for value in row:
            common = gcd(value, common)
        active.append(tuple(v // (common or 1) for v in row))


def chain_tail(k, version, private=2, heads=2):
    core = (0,0,1) + tuple((1 << j)-1 for j in range(3,k))
    if private == 2:
        extra = (1,version)
    elif heads == 3:
        extra = (1,1,version)
    else:
        extra = (1, 1 | (1 << k),version)
    return canonical(core+extra,k)


def endpoint_certificates():
    starts = third_cases(2,2,1)
    current = set()
    for spent, kind, pred in starts:
        if kind == 'w':
            require(comparison_exclusion(pred,3,6), "w-only third vertex")
        elif not structural_exclusion(pred,3) and not comparison_exclusion(pred,3):
            current.add((spent,pred))
    expected = [(223,39),(222,43),(620,69),(1042,34),(445,20),(270,6),
                (98,5),(61,3),(44,2)]
    finite = {}
    for k,(tried,kept) in enumerate(expected,4):
        candidates = {(spent+ex, canonical(q,k)) for spent,p in current
                      for ex in range(2-spent) for q in prefix_children(p,k-1,ex)}
        current = {(spent,p) for spent,p in candidates
                   if not structural_exclusion(p,k) and not comparison_exclusion(p,k)}
        require((len(candidates), len(current)) == (tried,kept), "budget-one enumeration")
        if 8 <= k <= 11:
            rest = [p for _,p in current if not slot_exclusion(p,k,2*k)]
            finite[k] = len(rest)
            require(all(deadline_exclusion(p,k,2*k) for p in rest), "bounded completion")
    require(finite == {8:18,9:4,10:3,11:0}, "small middle certificates")
    require(current == {(1,chain_tail(12,q)) for q in (2,3)}, "two ordinary tails")
    for heads, expected_table in [(2,[(658,122),(888,75),(987,6),(142,3),(56,2)]),
                                  (3,[(973,110),(4814,86),(1896,2)])]:
        k = 3 + len(expected_table)
        table, final, wild = end_layers(3,heads,1,k)
        require(not wild and table == expected_table and
                set(final) == {(1,chain_tail(k,q,3,heads)) for q in (2,3)},
                "three-private minimum-budget tails")

def fragments(state):
    a,b,c = [d//4 for d in state[1:]]
    return a+max(0,b-a)+max(0,c-b)


def residue_targets(node, even, odd):
    phase,state = node
    for j, d in enumerate(state):
        legal = True
        for i, lower in enumerate(state):
            residue = (j-i) % 4
            limit = even[(phase+i) % 2] if residue == 2 else odd[residue//2]
            if residue and limit is not None and d+4-lower > limit:
                legal = False
                break
        if not legal:
            continue
        after = list(state)
        after[j] += 4
        m = min(after)
        yield ((phase+m) % 2,tuple(after[(m+i) % 4]-m for i in range(4)))


def trim(vector):
    shift = max(0,max(vector).bit_length()-90)
    return [max(1,v >> shift) for v in vector]


def residue_bound(even, tilt, depth=12, rounds=120):
    """Squared upper or lower growth bound, with both parities retained."""
    if tilt is None:
        nodes = [(0,(0,1,2,3))]
        index = {nodes[0]:0}
        rows = []
        for node in nodes:
            row = []
            for t in residue_targets(node,even,(17,15)):
                if t not in index:
                    index[t] = len(nodes)
                    nodes.append(t)
                row.append(index[t])
            rows.append(row)
        def mult(v):
            return [sum(v[j] for j in row) for row in rows]
        scale = 1
        size = len(nodes)
    else:
        nodes = []
        for a,b,c in product(range(depth+1),repeat=3):
            state = (0,1+4*a,2+4*b,3+4*c)
            if fragments(state)>depth:
                continue
            for phase in (0,1):
                if all(even[(phase+i)%2] is None or
                       abs(state[(i+2)%4]-state[i]) <= even[(phase+i)%2] for i in (0,1)):
                    nodes.append((phase,state))
        index = {t:i for i,t in enumerate(nodes)}
        outer = len(nodes)
        size = outer+1
        rows = [[index.get(t,outer) for t in residue_targets(node,even,(None,None))]
                for node in nodes]
        level = [fragments(s) for _,s in nodes]
        edge = [i for i,h in enumerate(level) if h==depth]+[outer]
        num,den = tilt.numerator,tilt.denominator
        scale=den**(depth+1)
        weights=[num**h*den**(depth+1-h) for h in level]
        def mult(v):
            return [w*sum(v[j] for j in row) for row,w in zip(rows,weights)] + [
                4*num**(depth+1)*max(v[j] for j in edge)]
    v = [1<<80]*size
    for _ in range(rounds):
        v = trim(mult(v))
    twice = mult(mult(v))
    ratios = [Q(b, a*scale**2) for a,b in zip(v,twice)]
    return (min(ratios) if tilt is None else max(ratios)),size

def rational_gap_checks():
    # log(3) = 2 atanh(1/2). The geometric upper tail is deliberately loose.
    t = Q(1,2)
    lnlo = 2*sum(t**(2*j+1)/(2*j+1) for j in range(24))
    lnhi = lnlo+2*t**49/(49*(1-t*t))
    cubelo,cubehi = Q(1442249570307,10**12),Q(1442249570308,10**12)
    require(cubelo**3 < 3 < cubehi**3, "cubic bracket")
    klo,khi = 3-lnhi/(cubelo-1),3-lnlo/(cubehi-1)
    require(Q(51585,100000)<klo<khi<Q(51586,100000), "affine intercept")
    require(Q(2,3)-Q(3,2)*(lnhi-1)>khi and
            3-(1+Q(2,3))**3/2-(lnhi-1)*Q(3,2)>khi, "large hazard endpoints")
    require((1-klo)/(3*(lnlo-1)) < Q(163653,100000), "finite mean")
    require((lnlo-1)*20+klo > Q(7,3), "hazard range for small periods")
    # Round costs down and rewards up; at most p phases can use the budget p.
    div,scale,pmax = 2400,1000,5
    choices = {scale:0}
    for j in range(div//20,div):
        q,upper = Q(j,div),Q(j+1,div)
        power,k = 1,0
        while power < 3:
            k += 1
            power *= 1+q
        cost = max(Q(2,3),min(k-(1+z)**k/(3*z) for z in (q,upper)))
        reward = -((-scale*div)//(3*j))
        w = (scale*cost).__floor__()
        choices[w] = max(choices.get(w,0),reward)
    feasible = []
    for w,h in sorted(choices.items()):
        if not feasible or h>feasible[-1][1]:
            feasible.append((w,h))
    dp = [0]*(scale*pmax+1)
    for p,claimed in enumerate((1507,3159,4806,6458,8117),1):
        nxt = [-10**6]*len(dp)
        for w,h in feasible:
            for j in range(w,len(dp)):
                nxt[j] = max(nxt[j],h+dp[j-w])
        dp = nxt
        require(dp[scale*p]==claimed, "periodic hazard budget")


def classify_checks():
    for p,h,expected in [(2,12,(1328,1133,191,4)), (3,6,(1468,1465,3,0))]:
        counts = Counter()
        oriented = 0
        for rows in periodic_rules(p,h):
            if min(rows[i:]+rows[:i] for i in range(p)) != rows:
                continue
            width = band_width(rows)
            # The min-cost orbit permutation agrees with direct antichain search.
            def cost(i,j):
                d=(j-i)%p or p
                while rows[i] & (1<<d):
                    d+=p
                return (i+d-j)//p
            assignment = min(sum(cost(i,j) for i,j in enumerate(perm))
                             for perm in permutations(range(p)))
            require(assignment == width and (p!=2 or two_width(rows)==width),
                    "periodic width formula")
            if width != 4:
                continue
            oriented += len({rows[i:]+rows[:i] for i in range(p)})
            answer = periodic_balanced(rows,max(rows).bit_length()-1,(5,15,42))
            require(answer is not None, "unresolved periodic rule "+str(rows))
            counts[answer[0]] += 1
        require((sum(counts.values()),counts[5],counts[15],counts[42])==expected,
                "short-band census")
        print("period",p,"span",h,"labelled",oriented,"rotation classes",expected[0])


def residue_checks():
    # lower caps, upper caps, tilt, lower floor, upper ceiling (squared rates).
    table = [
        ((6,6),(6,6),Q(31,32),10037293,9056565),
        ((6,10),(6,10),Q(31,32),11123526,10010250),
        ((6,14),(6,14),Q(15,16),11535708,9322967),
        ((6,18),(6,None),Q(15,16),11703453,9396867),
        ((10,10),(10,10),Q(31,32),12319486,11069453),
        ((10,14),(10,None),Q(15,16),12765454,10315954),
        ((14,14),(None,None),Q(15,16),13215001,10698334)]
    for lower,upper,x,lo,hi in table:
        true_lo,_=residue_bound(lower,None)
        true_hi,_=residue_bound(upper,x)
        require(lo<=true_lo*10**6 and true_hi*10**6<=hi and
                Q(hi,lo)**5 < x**16, "heterogeneous two-step supersolution")
    # One-step exterior supersolution, valid at both flat finite endpoints.
    x = Q(8,9)
    depth = 11
    # A squared bound alone has a possible last-step factor. Verify the one-step
    # constant directly with a phase-independent relaxation.
    states=[(0,1+4*a,2+4*b,3+4*c) for a,b,c in product(range(depth+1),repeat=3)
            if fragments((0,1+4*a,2+4*b,3+4*c))<=depth]
    outer=len(states)
    index={s:i for i,s in enumerate(states)}
    rows=[[index.get(t,outer) for _,t in residue_targets((0,s),(None,None),(None,None))]
          for s in states]
    border=[i for i,s in enumerate(states) if fragments(s)==depth]+[outer]
    scale=9**12
    weights=[8**fragments(s)*9**(12-fragments(s)) for s in states]
    def apply(v):
        return [w*sum(v[j] for j in row) for w,row in zip(weights,rows)]+[
            4*8**12*max(v[j] for j in border)]
    v=[1<<72]*(outer+1)
    for _ in range(60):
        v=trim(apply(v))
    require(all(a*10**6<=2995458*scale*b for a,b in zip(apply(v),v)), "flat-to-flat tilt")
    require(Q(2995458,10**6)**1000 < Q(3634,1000)**1000*x**1637,
            "finite entropy threshold")
    # Disjoint flat blocks of 256 and arbitrary deterministic leftovers.
    multi=factorial(256)//factorial(64)**4
    require(multi*1000**256>3634**256, "large cross-threshold block")

def sparse_checks():
    for step,h,period,deleted,start,end,targets,bulk_span,bulk_hi,threshold in [
            (3,4,2**17,((0,4),(2,3)),-12,18,
             ((0,39297,39326),(2,41232,41244),(3,40278,40301)),
             (-24,26),Q(33264,100000),Q(1,3)),
            (2,3,2**15,((-2,3),(0,2),(1,2),(0,3)),-12,16,
             ((-2,38194,38198),(0,47555,47556)),(-15,17),Q(276394,10**6),Q(28,100))]:
        holes={(i%period,d) for i,d in deleted}
        less=lambda i,j: j-i>=step and (i%period,j-i) not in holes
        band=Band(h,less,period)
        pairs=[(a,a+1) for a,_,_ in targets]
        rows=band.bridges(start,end,pairs)
        for _,_,v in rows:
            for x,(_,lo,hi) in zip(v[1:],targets):
                require(lo*v[0]<10**5*x<hi*v[0], "sparse localized probabilities")
        pure=Band(h,lambda i,j: j-i>=step,1)
        require(all(Q(w,n)<bulk_hi for _,_,(n,w) in pure.bridges(*bulk_span,[(0,1)])),
                "pure collar")
        require(((period-97)*bulk_hi+97)/period<threshold, "sparse mean")
        anti=(2,3,4,5) if step==3 else (0,1,2,3)
        square=(0,3,1,4) if step==3 else (-2,0,-1,1)
        require(all(not less(i,j) for i,j in combinations(anti,2)) and
                {(i,j) for i in square for j in square if less(i,j)}==
                {(square[0],square[1]),(square[2],square[3])}, "sparse shapes")


def local_checks():
    for step,expected in [(2,(1370,15)),(3,(1383,2))]:
        counts=Counter()
        for pred in natural_posets(6):
            if island_width(step,pred)!=4:
                continue
            answer=find_island_pair(step,pred,(3,))
            require(answer is not None, "six-label island")
            _,(a,b)=answer
            counts[b-a]+=1
        require((counts[1],counts[2])==expected, "six-label island census")
    four = (0,0,0,0)
    gap = Band(3,island_order(3,four))
    result=gap.bridges(-1,5,[(1,2)])
    require((0,0,(76,19)) in result, "minimal short boundary failure")
    island=(0,0,0,0,2,4)
    band=Band(5,island_order(2,island))
    pairs=[(1,2),(2,3),(3,4)]
    rows=[v for _,_,v in band.bridges(0,6,pairs)]
    require(rows==[(180,90,60,60),(30,15,10,10),(60,20,30,20),(12,4,6,4)],
            "strict Farkas witness")
    require(all(3*sum(v[1:])>3*v[0] for v in rows) and
            all(min(3*v[j]-v[0] for v in rows)==0 for j in (1,2,3)), "joint margins")
    # Localized product tilt on three comparisons. Under these bridges both
    # labels of every queried pair are internal, so an event is charged once.
    z=Q(63,64)
    for start_state,end_state,v in band.bridges(0,6,pairs):
        paths={start_state:Q(1)}
        for k in range(6):
            nxt={}
            for s,weight in paths.items():
                base=k-bin(s).count('1')
                for offset,t in band.steps(k,s):
                    hit=any(base+offset==b and a>=base and not s&(1<<(a-base)) for a,b in pairs)
                    nxt[t]=nxt.get(t,0)+weight*(z**3 if hit else 1)
            paths=nxt
        require(paths[end_state]<v[0]*z**3, "localized joint pressure")

    # All transitive single/double deletions of the three-semiorder that have width four.
    patterns=[{(0,3)}]+[{(0,3),(i,d)} for i in range(-36,37) for d in range(3,7)
                         if (i,d)!=(0,3)]
    checked=0
    worst=1
    for holes in patterns:
        def less(i,j):
            return j-i>=3 and (i,j-i) not in holes
        if any(any(less(i,t) and less(t,i+d) for t in range(i+1,i+d)) for i,d in holes):
            continue
        band=Band(6,less)
        pairs=[(i,i+1) for i in (0,2,1,-1,3)]
        rows=band.bridges(-12,16,pairs)
        margin=max(min(Q(min(v[j],v[0]-v[j]),v[0]) for _,_,v in rows)
                   for j in range(1,len(pairs)+1))
        worst=min(worst,margin)
        require(margin*(1+z+z*z)>1,"single/double deletion tilted margin")
        checked+=1
    print("three-semiorder anchored deletion patterns",checked,"minimum certified balance",worst)
    two=Band(3,island_order(2,four))
    cutoff=Q(1)/(1+z+z*z)
    require(any(all(cutoff<Q(w,n)<1-cutoff for _,_,(n,w) in two.bridges(-9,13,[(i,i+1)]))
                for i in range(3)), "three minimal deletions in the two-semiorder")

    # Explicit asymmetric 1+3 orbit cover and a cross-parity gap after a comparison.
    for c,d,holes in [(0,5,set()),(0,4,{1})]:
        def less(i,j):
            if j<=i:
                return False
            t=j//2-i//2
            if i%2==j%2:
                return t >= (2 if holes else (3 if i%2 else 1))
            return t>=d if i%2 else t>=c and t not in holes
        rules=tuple(sum(1<<a for a in range(1,12) if not less(i,i+a)) for i in (0,1))
        require(two_width(rules)==band_width(rules)==4 and less(0,1) and
                (not holes or not less(0,3)), "asymmetric and gapped examples")
        require(periodic_balanced(rules,max(rules).bit_length()-1,(5,15)) is not None,
                "asymmetric and gapped balances")

def deterministic_checks():
    # Finite coarea for each label edge separately implies every weighted interval identity.
    for word in permutations(range(6)):
        ranks=[word.index(i)+1 for i in range(6)]
        for i in range(5):
            hits=[k for k in range(1,6) if i not in word[:k] and i+1 in word[:k]]
            require(hits==list(range(ranks[i+1],ranks[i])) and
                    len(hits)==max(0,ranks[i]-ranks[i+1]), "finite coarea")
    for n in (2,3,8):
        colors=(0,1)*n+(2,3)*n
        occupied=[t>=2 for t in colors]
        require(sum(not a and b for a,b in zip(occupied,occupied[1:]))==1,
                "bounded-run counterfamily")
    # Check the mixed-block inequality on nonuniform blocks and all chain fronts.
    patterns=[(0,1,0,2,0,3),(0,1,2,3),(2,3,1,0,3,1,0,2)]
    for block in patterns:
        c,d=block.count(1),block.count(2)
        for fronts in product(range(5),repeat=4):
            word=block*5
            counts=[0]*4
            present=[]
            for color in word:
                present.append(counts[color]<fronts[color])
                counts[color]+=1
            mixed=sum(0<sum(present[i:i+len(block)])<len(block)
                      for i in range(0,len(word),len(block)))
            changes=sum(not a and b for a,b in zip(present,present[1:]))
            require(abs(d*fronts[1]-c*fronts[2])<=c*d*mixed and mixed<=2*changes+1,
                    "mixed blocks constrain fragmentation")
    # Exact sine-product eigenvector in the K=6 affine alcove, with sqrt(3)
    # represented by the exponent modulo two. Four increments, collisions killed.
    def eigen_entry(y):
        coef,parity=1,0
        for a,b in combinations(y,2):
            gap=b-a
            if gap in (0,6):
                return 0,0
            if gap in (2,4):
                coef*=3 if parity else 1
                parity^=1
            if gap==3:
                coef*=2
        return coef,parity
    for tail in combinations(range(1,6),3):
        y=(0,)+tail
        value,parity=eigen_entry(y)
        weighted=[0,0]
        for j in range(4):
            z=tuple(a+int(i==j) for i,a in enumerate(y))
            coef,sign=eigen_entry(z)
            weighted[sign]+=coef
        require(weighted[parity]==0 and weighted[1-parity]==value*(3 if parity else 1),
                "alcove eigenfunction")
    # Exact binomial moment fixture for the symmetrized one-dimensional projection.
    dist={0:1}
    for t in range(1,41):
        out={}
        for s,n in dist.items():
            for d,m in [(-1,1),(0,2),(1,1)]:
                out[s+d]=out.get(s+d,0)+m*n
        dist=out
        require(sum(n*s*s for s,n in dist.items())*2 == t*4**t and
                sum(n*s**4 for s,n in dist.items())*4 == (3*t*t-t)*4**t,
                "lazy walk moments")
        for offset in (0,1,-3,17):
            require(24*sum(n for s,n in dist.items() if 4*(offset+s)**2>=t)>=4**t,
                    "uniform occupation test")
    m=2**23
    block=24*2**64
    require(Q(2*4096,m**3)<Q(1,512*m*m) and
            Q(4*70,block)<Q(1,512*m*m) and block+1<2**70,
            "explicit mixed-cover large-threshold constants")


def main():
    deterministic_checks()
    rational_gap_checks()
    residue_checks()
    print("PASS finite coarea, hazard bounds, confinement and seven two-step envelopes")
    sparse_checks()
    local_checks()
    print("PASS sparse periods, two-sided islands, localized tilts and boundary obstruction")
    endpoint_certificates()
    print("PASS budget-one ends, finite deadlines and both median charges")
    classify_checks()
    print("PASS periodic orbit classification and all finite-window certificates")


def chart_masks(L,a,b,u,v):
    c=L//2
    def less(i,j):
        off=j//2-i//2
        if i%2==j%2:
            return off>0 and (off%2==0 or off>=(b if i%2 else a))
        lo,t=(L-c,v) if i%2 else (c,u)
        return off>=lo+(t if (off-lo)%2 else 0)
    h=2*(max(a,b,c+u,L-c+v)+1)
    return tuple(sum(1<<t for t in range(1,h+1) if not less(i,i+t)) for i in (0,1))

class ChartGraph:
    def __init__(self,L,a,b,u,v):
        rule=chart_masks(L,a,b,u,v)
        # Pair each even strand with its nearest forward odd strand.
        r=1+2*((L//2)%2)
        residues=(0,r,2,4-r)
        dist=[]
        for i in residues:
            row=[]
            for j in residues:
                x=(j-i)%4 or 4
                while rule[i%2]&(1<<x):x+=4
                row.append(x)
            dist.append(row)
        def valid(pt):
            s,t,z=pt
            front=(0,4*s+r,4*z+2,4*(z+t)+4-r)
            return all(front[j]-front[i]<=dist[i][j] for i in range(4) for j in range(4))
        self.nodes=[(0,0,0)]
        idx={(0,0,0):0}
        delta=((-1,0,-1),(1,0,0),(0,-1,1),(0,1,0))
        edges=[[] for _ in delta]
        self.good=[]
        for i,(s,t,z) in enumerate(self.nodes):
            offs=(0,4*s+r,4*z+2,4*(z+t)+4-r)
            for axis,(ds,dt,dz) in enumerate(delta):
                target=(s+ds,t+dt,z+dz)
                if target not in idx:
                    if not valid(target):continue
                    idx[target]=len(self.nodes)
                    self.nodes.append(target)
                j=idx[target]
                edges[axis].append((i,j))
                if axis in (1,3):
                    prev=residues.index(residues[axis]-1)
                    if offs[axis]-1 >= offs[prev]:
                        self.good.append((i,j))
        mins=list(map(min,zip(*self.nodes)))
        maxs=list(map(max,zip(*self.nodes)))
        steps=[1,maxs[0]-mins[0]+1,(maxs[0]-mins[0]+1)*(maxs[1]-mins[1]+1)]
        self.size=steps[2]*(maxs[2]-mins[2]+1)
        self.slots=[sum((p-m)*d for p,m,d in zip(node,mins,steps)) for node in self.nodes]
        self.edges=edges
        self.delta=[sum(x*y for x,y in zip(move,steps)) for move in delta]

class PackedTransfer:
    def __init__(self,graph,bits):
        self.g=graph
        self.bits=bits
        self.byte=bits//8
        self.one=self.pack([1]*len(graph.nodes))
        self.forward=[]
        self.limit=1<<bits
        for k,edges in enumerate(graph.edges):
            sources={i for i,j in edges}
            source=self.pack([self.limit-1 if i in sources else 0 for i in range(len(graph.nodes))])
            shift=graph.delta[k]*bits
            self.forward.append((-shift,source))

    def pack(self,values):
        data=bytearray(self.byte*self.g.size)
        for slot,v in zip(self.g.slots,values):
            i=slot*self.byte
            data[i:i+self.byte]=v.to_bytes(self.byte,'little')
        return int.from_bytes(data,'little')

    def unpack(self,v):
        data=v.to_bytes(self.g.size*self.byte,'little')
        return [int.from_bytes(data[i*self.byte:(i+1)*self.byte],'little') for i in self.g.slots]


def ratio_range(a,b):
    lo=hi=0
    for i,(x,y) in enumerate(zip(a,b)):
        if x*b[lo]<a[lo]*y:lo=i
        if x*b[hi]>a[hi]*y:hi=i
    return Q(a[lo],b[lo]),Q(a[hi],b[hi])


@lru_cache(None)
def chart_rates(case, goal, tilt):
    """Fourth-power Collatz bounds. Tilt entries concern both orientations of E_i,O_i."""
    graph=ChartGraph(*case)
    mat=PackedTransfer(graph,256)
    p,q=tilt,tilt+1
    scale=p*q*q
    win_weight,other_weight=p**3,q**3
    # A state may emit two odd heads. Use the individual edge mark in that case.
    edge_set=set(graph.good)
    masks=[]
    for axis in (1,3):
        sources={i for i,j in graph.edges[axis] if (i,j) in edge_set}
        masks.append(mat.pack([mat.limit-1 if i in sources else 0 for i in range(len(graph.nodes))]))
    def mult(vec, orientation):
        arr=[((vec<<ds) if ds>=0 else (vec>>-ds))&mask for ds,mask in mat.forward]
        if not orientation:
            return sum(arr)
        wins=(arr[1]&masks[0])+(arr[3]&masks[1])
        misses=arr[1]+arr[3]-wins
        if orientation==1:
            return (arr[0]+arr[2])*scale+wins*win_weight+misses*other_weight
        return (arr[0]+arr[2])*scale+wins*other_weight+misses*win_weight
    answer=[]
    for orientation in ((1,2) if tilt else (0,)):
        vec=mat.one<<75
        for _ in range(goal//8):
            for _ in range(8):
                vec=mult(vec,orientation)
            vals=mat.unpack(vec)
            shift=max(0,max(vals).bit_length()-80)
            vals=[max(1,x>>shift) for x in vals]
            vec=mat.pack(vals)
        for _ in range(4):
            vec=mult(vec,orientation)
        lo,hi=ratio_range(mat.unpack(vec),vals)
        answer.append(lo if orientation==0 else hi/scale**4)
    return max(answer)


def centered_cases(L,limit):
    for t in range(1,(L+1 if L%2 else limit),2):
        top=L if L%2 else L+t
        for a in range(max(3,t),top+1,2):
            for b in range(a,top+1,2):
                for v in range(t,a+1,2):
                    yield (L,a,b,t,v)


def cover_cases(cases):
    """Every legal graph in a box contains its lower graph and lies in its upper graph."""
    if not cases:
        return 0
    lo=tuple(map(min,zip(*cases)))
    hi=tuple(map(max,zip(*cases)))
    stages=[(32,7),(96,7)]
    if len(cases)<=4:
        stages += [(96,31),(256,7),(256,31)]
    for goal,tilt in stages:
        ordinary=chart_rates(lo,goal,0)
        if chart_rates(hi,goal,tilt) < ordinary:
            return 1
    if len(cases)==1:
        rows=chart_masks(*lo)
        band=Band(max(rows).bit_length()-1,lambda i,j: j>i and not rows[i%2]&(1<<(j-i)),2)
        for pad in (42,90,180):
            h=band.h
            result=band.bridges(-h-pad,h+2+pad,[(0,1)])
            if all(n<=3*w<=2*n for _,_,(n,w) in result):
                return 1
        raise ValueError("unresolved centered chart "+str(lo))
    axis=max(range(1,5),key=lambda i:hi[i]-lo[i])
    pivot=(lo[axis]+hi[axis])//2
    return (cover_cases([c for c in cases if c[axis]<=pivot])+
            cover_cases([c for c in cases if c[axis]>pivot]))


def walk_bound():
    x=Q(255,256)
    K=50
    scale=256**(K+1)
    weights=[255**i*256**(K+1-i) for i in range(K+1)]
    def mult(v):
        return ([2*weights[0]*v[1]]+[weights[i]*(v[i-1]+v[i+1]) for i in range(1,K+1)]
                +[2*255**(K+1)*max(v[K:])])
    v=[1<<80]*(K+2)
    for _ in range(500):
        v=trim(mult(v))
    high=Q(384260892,10**8)
    require(all(y<=high*scale**2*q for y,q in zip(mult(mult(v)),v)), "binary walk tilt")
    thresholds={4:25,6:19,8:19,10:19,12:21,14:21}
    for L,t in thresholds.items():
        def line(v):
            return [a+b for a,b in zip([0]+v[:-1],v[1:]+[0])]
        g=[1<<80]*(L//2+1)
        for _ in range(180):
            g=trim(line(g))
        gu=max(Q(a,b) for a,b in zip(line(line(g)),g))
        ordinary=chart_rates((L,t,t,t,t),256,0)
        require((high*gu)**50 < ordinary**25*x**416, "two-copy lower box "+str(L))
    return thresholds


def chart_checks():
    cuts=walk_bound()
    for L in range(4,15):
        cases=list(centered_cases(L,cuts.get(L,0)))
        rest=[c for c in cases if not (L%2==0 and c[3]==c[4]) and
              max(chart_masks(*c)).bit_length()-1>12]
        leaves=cover_cases(rest)
        print("centered chart",L,"finite cases",len(cases),"extra cases",len(rest),"certificates",leaves,
              flush=True)
    chart_rates.cache_clear()



def subsets(items):
    return (frozenset(i for j,i in enumerate(items) if mask & (1<<j))
            for mask in range(1<<len(items)))


def asymmetric_checks():
    # Centered crossing chart L=4, at least one internal orbit has step 3.
    rules=set()
    for a_gap in subsets((1,2,5)):
        for b_gap in subsets((1,2,3,5,6,9,10,13,17)):
            if 1 not in a_gap or 1 not in b_gap or (2 not in a_gap and 2 not in b_gap):
                continue
            common=sorted(a_gap&b_gap)
            for cg,dg in product(subsets(common),repeat=2):
                if tuple(sorted(cg))>=tuple(sorted(dg)):
                    continue
                def less(i,j):
                    if j<=i:
                        return False
                    diff=j//2-i//2
                    if i%2==j%2:
                        return diff not in (a_gap if i%2==0 else b_gap)
                    return diff>=2 and diff-2 not in (dg if i%2 else cg)
                rows=tuple(sum(1<<s for s in range(1,36) if not less(i,i+s)) for i in (0,1))
                if not any(less(i,k) and less(k,i+s) for i,row in enumerate(rows)
                           for s in range(1,row.bit_length()) if row&(1<<s)
                           for k in range(i+1,i+s)):
                    rules.add(rows)
    require(len(rules)==28,"crossing chart with step three")
    wide=0
    for rows in sorted(rules):
        h=max(rows).bit_length()-1
        if h<=12:
            continue
        wide+=1
        band=Band(h,lambda i,j:j>i and not rows[i%2]&(1<<(j-i)),2)
        require(any(all(n<=3*w<=2*n for _,_,(n,w) in band.bridges(-h-p,h+p+2,[(0,1)]))
                    for p in (8,24,64)), "step-three crossing comparison")
    require(wide==5,"step-three bands outside short census")

    for L in range(5,22,2):
        c=L//2
        for a in range(4,L+3,3):
            for b in range(5,L+3,3):
                if max(a,b)>2*min(a,b) or max(a,b)-3>=L:
                    continue
                def less(i,j):
                    if j<=i:
                        return False
                    diff=j//2-i//2
                    if i%2==j%2:
                        return i%2==0 or diff%3==0 or diff>=(0,a,b)[diff%3]
                    return diff>=(L-c if i%2 else c)
                h=max(t for t in range(1,2*L+3) if any(not less(i,i+t) for i in (0,1)))
                if h<=12:
                    continue
                band=Band(h,less,2)
                require(any(all(n<=3*w<=2*n for _,_,(n,w) in band.bridges(-h-p,h+p+2,[(0,1)]))
                            for p in (12,32,64)), "short asymmetric cover")
    # For a wide cross interval the strip of relative color counts is available.
    def strip(v):
        return [2*v[1]]+[a+b for a,b in zip(v[:-2],v[2:])]+[v[-2]]
    v=[1<<80]*19
    for _ in range(500):
        v=trim(strip(v))
    low=min(Q(a,b) for a,b in zip(strip(strip(v)),v))
    x=Q(255,256)
    require(low>Q(3972722,10**6) and 3-Q(44,7*33)**2>Q(2963,1000) and
            (Q(384260892,10**8)*3/(low*Q(2963,1000)))**25<x**129,
            "uniform large-L asymmetric comparison")
    walk=Q(384260892,10**8)
    alcove=4-10*Q(22,700)**2
    require((4*walk/alcove**2)**25 < x**208 and (walk/low)**25 < x**208,
            "alternating-chain four-color and two-group comparisons")
    require(4*(100+3)+7 < 2*211 and 2*(210+4+2)+1 < 2*218-1 and
            2*(18+2*220)+3 < 2*460 and 3*(459+4)==1389 and
            2*(2+1389-1)+1==2781, "centered two-period span cutoff")


def poly_reduce(coeff,modulus):
    coeff=list(coeff)
    while len(coeff)>=len(modulus):
        value=coeff.pop()
        off=len(coeff)-len(modulus)+1
        for j,b in enumerate(modulus[:-1]):
            coeff[off+j]-=value*b
    return tuple(coeff+[0]*(len(modulus)-1-len(coeff)))


def field_sign(coeff,modulus):
    coeff=poly_reduce(coeff,modulus)
    if not any(coeff):
        return 0
    lo,hi=Q(0),Q(1)
    while True:
        lower=sum(v*(lo if v>=0 else hi)**j for j,v in enumerate(coeff))
        upper=sum(v*(hi if v>=0 else lo)**j for j,v in enumerate(coeff))
        if lower>0 or upper<0:
            return 1 if lower>0 else -1
        mid=(lo+hi)/2
        if sum(v*mid**j for j,v in enumerate(modulus))>0:
            hi=mid
        else:
            lo=mid


def island_bulk_counts(step,pred,pairs,start,end):
    """Perron-weighted total and reverse counts as polynomials in the reciprocal root."""
    require(step in (2,3),"background step")
    band=Band(max(step-1,len(pred)-1),island_order(step,pred))
    t=(0,1)
    if step==2:
        modulus=(-1,1,1)
        left=right={0:(1,),2:t}
    else:
        modulus=(-1,1,1,3,1)
        a,b=(0,1,1),(0,0,2,1)
        left={0:(1,),2:a,4:t,6:b}
        right={0:(1,),2:a,4:b,6:t}
    require(start<=-step and end>=len(pred)+step, "outside the core")
    coeffs=[[0]*7 for _ in range(len(pairs)+1)]
    for first,last,row in band.bridges(start,end,pairs):
        for k,n in enumerate(row):
            for i,a in enumerate(left[first]):
                for j,b in enumerate(right[last]):
                    coeffs[k][i+j]+=a*b*n
    return modulus,[poly_reduce(c,modulus) for c in coeffs]


def island_balanced_pairs(step,pred):
    """Decide balance for any naturally labeled legal finite core of resulting width <=4."""
    size=len(pred)
    require(step in (2,3) and all(0<=p<1<<i and all(
        not p&(1<<j) or not pred[j]&~p for j in range(i)) for i,p in enumerate(pred)),
            "invalid core predecessors")
    require(island_width(step,pred) in (2,3,4),"core exceeds width four")
    less=island_order(step,pred)
    pairs=[(i,j) for i in range(-50,size+51) for j in range(i+1,max(size,i+step))
           if not less(i,j)]
    if not pairs:
        return []
    mod,counts=island_bulk_counts(step,pred,pairs,-55,size+56)
    result=[]
    for pair,win in zip(pairs,counts[1:]):
        if (field_sign([3*w-n for w,n in zip(win,counts[0])],mod)>=0 and
                field_sign([2*n-3*w for w,n in zip(win,counts[0])],mod)>=0):
            result.append(pair)
    return result


def algebraic_islands():
    cases=[(2,[(418,258),(180,111),(209,129),(180,111)]),
           (3,[(3314,3910,5214,1507),(1414,1672,2226,643),(1163,1365,1822,527),
               (1414,1672,2226,643)])]
    for step,expected in cases:
        core=(0,0,0,0)
        _,counts=island_bulk_counts(step,core,[(0,1),(1,2),(2,3)],-3,7)
        require(counts==expected,"exact two-sided Perron weights")
        require((1,2) in island_balanced_pairs(step,core) and
                not island_balanced_pairs(step,()),"island decision")
    band=Band(2,lambda i,j:j-i>=3,1)
    require(all(3*w<n for _,_,(n,w) in band.bridges(-24,26,[(0,2)])),
            "second gap in the three-background")


def asym_frag(h,b,c):
    # O first missing at zero; heads 0,1+3b,2+3c. E first missing at h.
    return sum(max(0,(f-h)//3) + max(0,(h-2-f)//3+1)
               for f in (0,1+3*b,2+3*c))
def asym_ok(f,a,b):
    return all(cap is None or max(f[(i+j)%3]-f[i] for i in range(3))<=cap
               for j,cap in ((1,a),(2,b)))
def asym_children(s,a,b):
    h,y,z=s
    f=[0,1+3*y,2+3*z]
    yield h+1,y,z
    for i in range(3):
        g=f[:]
        g[i]+=3
        if not asym_ok(g,a,b):continue
        m=min(g)
        yield h-m,(g[(m+1)%3]-m)//3,(g[(m+2)%3]-m)//3
def asym_graph(a,b,L,depth):
    if L is not None:
        c=L//2; d=L-c
        def ok(s):
            h,y,z=s
            return h<=d and max(0,1+3*y,2+3*z)<=h+c+2
        nodes=[(0,0,0)]
        idx={nodes[0]:0}
        rows=[]
        for s in nodes:
            row=[]
            for t in asym_children(s,a,b):
                if not ok(t):continue
                if t not in idx:
                    idx[t]=len(nodes)
                    nodes.append(t)
                row.append(idx[t])
            rows.append(row)
        return rows,None
    nodes=[]
    for h in range(-3*(depth+2),3*(depth+2)+1):
        for y in range(2*depth+6):
            for z in range(2*depth+6):
                if asym_frag(h,y,z)<=depth and asym_ok((0,1+3*y,2+3*z),a,b):
                    nodes.append((h,y,z))
    idx={s:i for i,s in enumerate(nodes)}
    rows=[[idx.get(t,len(nodes)) for t in asym_children(s,a,b)] for s in nodes]
    return rows,[asym_frag(*s) for s in nodes]
@lru_cache(None)
def arb_rate(kind,a,b,L=23,num=7,den=8,depth=10,rounds=100):
    rows,levels=asym_graph(a,b,L if kind==0 else None,depth)
    if kind==0:
        def mult(v):
            return [sum(v[j] for j in row) for row in rows]
        scale=1
    else:
        scale=den**(depth+1)
        ws=[num**d*den**(depth+1-d) for d in levels]
        outer=len(rows)
        edge=[i for i,l in enumerate(levels) if l==depth]+[outer]
        def mult(v):
            return [w*sum(v[j] for j in row) for row,w in zip(rows,ws)]+[4*num**(depth+1)*max(v[j] for j in edge)]
    v=[1<<82]*(len(rows)+int(kind!=0))
    for _ in range(rounds):v=trim(mult(v))
    both=mult(mult(v))
    lo,hi=ratio_range(both,v)
    return (hi if kind else lo)/scale**2
@lru_cache(None)
def alt_heads(s):
    a,b,c,mask=s
    f=(0,1+4*a,2+4*b,3+4*c)
    g=tuple(f[(r-2)%4]+2-4*((mask>>((r-2)%4))&1) for r in range(4))
    return f,g

def alt_frag(s,t):
    f,g=alt_heads(s)
    return sum((max(0,g[(r+t)%4]-t-f[r])+
                max(0,f[(r+1)%4]-1-g[(r+t)%4]+t))//4 for r in range(4))

@lru_cache(None)
def alt_moves(s):
    f,g=alt_heads(s)
    mask=s[3]
    out=[]
    for r in range(4):
        h=list(f)
        flip=mask^(1<<r)
        if not mask&(1<<r):
            h[r]+=4
        m=min(h)
        flip=((flip>>m)|(flip<<(4-m)))&15
        out.append(tuple((h[(m+i)%4]-m)//4 for i in (1,2,3))+(flip,))
    return out
@lru_cache(None)
def alt_req(s):
    f,g=alt_heads(s)
    return tuple(max(y[(r+d+j)%4]-x[r]-d for r in range(4))
                 for j in (1,2,3) for x,y,d in ((f,f,0),(g,g,0),(f,g,2),(g,f,2)))
def alt_valid(s,caps):
    return all(c is None or w<=c for w,c in zip(alt_req(s),caps))
def alt_graph(caps,t,depth):
    if t is None:
        # Flat state in centered natural order after both orbits have emitted indices <0
        nodes=[(0,0,0,12)]
        # O heads must be 0,1,2,3: f_r+2-4bit_r.
        idx={nodes[0]:0}
        require(alt_valid(nodes[0],caps),'invalid lower flat')
        rows=[]
        good=[]
        for s in nodes:
            row=[]
            marks=[]
            f,g=alt_heads(s)
            for r,v in enumerate(alt_moves(s)):
                if v not in idx:
                    if not alt_valid(v,caps):continue
                    idx[v]=len(nodes)
                    nodes.append(v)
                row.append(idx[v])
                marks.append((1 if g[(r+2)%4]>=f[(r+2)%4] else -1) if s[3]&(1<<r) else 0)
            rows.append(row)
            good.append(marks)
        return rows,good
    nodes=[(a,b,c,m) for a,b,c in product(range(depth+1),repeat=3)
           if a+max(0,b-a)+max(0,c-b)<=depth for m in range(16)
           if alt_frag((a,b,c,m),t)<=depth and alt_valid((a,b,c,m),caps)]
    idx={v:i for i,v in enumerate(nodes)}
    rows=[[idx.get(v,len(nodes)) for v in alt_moves(s) if alt_valid(v,caps)] for s in nodes]
    return rows,[alt_frag(s,t) for s in nodes]

def fastsum(rows):
    # Constant padding at a zero coordinate.
    z=len(rows)+1
    return [tuple(row)+ (z,)*(4-len(row)) for row in rows]
@lru_cache(None)
def alt_rate(caps,t,x=Q(15,16),depth=12,rounds=110):
    rows,levels=alt_graph(caps,t,depth)
    moves=fastsum(rows)
    if t is None:
        def mult(v):
            v=v+[0,0]
            return [v[a]+v[b]+v[c]+v[d] for a,b,c,d in moves]
        scale=1
    else:
        den=x.denominator; num=x.numerator; scale=den**(depth+1)
        ws=[num**d*den**(depth+1-d) for d in levels]
        outer=len(rows)
        edge=[i for i,l in enumerate(levels) if l==depth]+[outer]
        def mult(v):
            top=4*num**(depth+1)*max(v[j] for j in edge)
            v=v+[0]
            return [w*(v[a]+v[b]+v[c]+v[d]) for (a,b,c,d),w in zip(moves,ws)]+[top]
    v=[1<<82]*(len(rows)+int(t is not None))
    for _ in range(rounds):v=trim(mult(v))
    both=mult(mult(v))
    lo,hi=ratio_range(both,v)
    return (hi if t is not None else lo)/scale**2

def alt_options(m):
    return [(m+i,m+j,m,m) for i,j in product((0,4),repeat=2)]+[(m+4,m+4,m+4,m),(m+4,m+4,m,m+4)]
def alt_rules(cap):
    a,b,u,v=[(base,)+cap[k::4] for k,base in enumerate((4,4,0,0))]
    if min(a)<2 or min(b)<2 or 3 in a or 3 in b or min(a)+min(b)<=4 or u==v:return False
    if a>b or u>v:return False
    for i,j in product(range(4),repeat=2):
        h=(i+j)%4
        if a[i]+a[j]<a[h] or b[i]+b[j]<b[h]:return False
        if min(a[i],b[i])+u[j]<u[h] or min(a[i],b[i])+v[j]<v[h]:return False
        if 4+u[i]+v[j]<max(a[h],b[h]):return False
    return True
def alt_cases():
    for i,j,k in product(range(1,46,4),range(2,46,4),range(3,46,4)):
        if i>=13 and k>=15:continue
        for a,b,c in product(alt_options(i),alt_options(j),alt_options(k)):
            if alt_rules(a+b+c):yield a+b+c


# Preorder subdivision of lexicographically sorted residue-two groups.
ALTERNATING_BOXES = (
    ".......aaaaaaaa..aaa.......aaaaaa.....aaaaaaa...........aaaa..aaa...aaaa....aaaaa....aaa"
    "aa.aa.aaa.......aaaaaaaa....a..aaaaaa..........aaaaa....aaaaaaaa......aaaaaaa.......aaaa"
    "aaaa...........aaa.a...aaaa...aaaaaaa.aa...aa....aa.baaaaaa...a.aaaa..........aaa.a...aa"
    "aa.aaaa..a...aaaaa......aaaaaaaa....aaaaa.........a.ba...aaaa....aaaa...abaa...aaaa....a"
    "aaaa....aaaaa......abaa......aaaa...abaa...abaa..baaaa.....aaaaaa........aaa..aaaaaaaa.."
    "......aaaa...aaaaaaa.aa......a..a...aaaaa.aaa...a...a...abaaaaaa..aaa.......aa..baaaaaaa"
    "......a...a...aaaaaa.ab....a...abaaaaab..aba.......aa..baaaaaaa....aa.aaaa.........a...a"
    "aaaaaaa..baa........a.aaaaaa.a...a.aaaaaa..a.baa....aaaab..............ba..baa..baa..baa"
    "..baa.baa....aaaaa....aaaaa.....aaaaaa....baaaa........aaaa...aaaa...aaaa...aaab...aaaaa"
    "...baab.......aaaaaaab.........aaa...aaaabbb......aaaaaaab...baba..........aaaa.aaaa...."
    ".baaaaa......a.aaaaaaa...baa.ba.........abaabaaaab.......bab..ba.aaa..a...a.abaaa..ba..b"
    "aa......a.abaaaab..bab........babaa...baaab..aa..bbbb........bab.bab.bab....bbbbbb...bbb"
    "a........baabbabbb.....bbbabbb.....bbabb...bbbb.....bbbbbb...babb....bbbbb...bbbbb..bbb."
    "..bbbbbbbbbbb"
)

def marked_upper(cap, rounds, p=7):
    rows, marks = alt_graph(cap, None, 0)
    q = p+1
    scale = p*q*q
    n = len(rows)
    def rate(hit, miss):
        coeff = {0:scale, 1:hit, -1:miss}
        edges = [tuple(z for j,m in zip(row,labels) for z in (j,coeff[m]))
                 + (n,0)*(4-len(row)) for row,labels in zip(rows,marks)]
        def apply(v):
            v = v+[0]
            return [i*v[a]+j*v[b]+k*v[c]+l*v[d] for a,i,b,j,c,k,d,l in edges]
        v = [1<<80]*n
        for _ in range(rounds):
            v = trim(apply(v))
        return ratio_range(apply(apply(v)), v)[1]/scale**2
    return max(rate(p**3,q**3), rate(q**3,p**3))

def new_chart_checks():
    # Values are squared rate bounds rounded outwards in millionths.
    for a,b,A,B,x,lower,upper in (
            (4,5,4,5,Q(19,20),8428433,7114433),
            (4,8,4,8,Q(15,16),8660037,7014631),
            (7,5,10,5,Q(15,16),9193655,7426516),
            (7,8,None,None,Q(9,10),9851608,7016389)):
        lo=arb_rate(0,a,b,17)
        hi=arb_rate(1,A,B,23,x.numerator,x.denominator,12,120)
        require(lo*10**6>=lower and hi*10**6<=upper and
                Q(upper,lower)**5<x**16, "asymmetric fragmentation")
    print("1+3 chart: four fragmentation envelopes at L=17")
    for bot,top,first,third,x,lower,upper in (
            ((6,)*4,(None,)*4,13,15,Q(7,8),13417461,8738984),
            ((2,6,2,2),(2,6,2,2),13,15,Q(31,32),9503510,8564189),
            ((6,2,2,2),(6,2,2,2),13,15,Q(31,32),9503510,8564189),
            ((6,6,2,2),(6,6,2,2),9,11,Q(31,32),11626534,10490591),
            ((6,6,6,2),(6,6,6,2),9,11,Q(15,16),12235709,9873215),
            ((6,6,2,6),(6,6,2,6),9,11,Q(15,16),12235709,9873215)):
        lo=alt_rate((first,)*4+bot+(third,)*4,None)
        hi=max(alt_rate((None,)*4+top+(None,)*4,t,x) for t in (-1,0,1,2))
        require(lo*10**6>=lower and hi*10**6<=upper and
                Q(upper,lower)**5<x**16,"alternating fragmentation")
    codes=iter(ALTERNATING_BOXES)
    tallies=Counter()
    def visit(cases):
        sign=next(codes)
        lo=tuple(map(min,zip(*cases)))
        hi=tuple(map(max,zip(*cases)))
        if sign in 'ab':
            n={'a':32,'b':72}[sign]
            require(marked_upper(hi,n)<alt_rate(lo,None,rounds=n),"marked rate box")
            tallies[n]+=1
            return
        require(sign=='.' and len(cases)>1,"subdivision symbol")
        axis=max(range(12),key=lambda i:hi[i]-lo[i])
        mid=(hi[axis]+lo[axis])//2
        visit([c for c in cases if c[axis]<=mid])
        visit([c for c in cases if c[axis]>mid])
    groups={}
    for case in alt_cases():
        groups.setdefault(case[4:8],[]).append(case)
    for _,cs in sorted(groups.items()):
        visit(cs)
    require(next(codes,None) is None and tallies=={32:473,72:126}
            and sum(map(len,groups.values()))==3027,"alternating box coverage")
    print("alternating chart: 3027 tuples, 599 certified boxes, all four staggers")
def groups_of(p,k):
    up=[sum(1<<j for j,d in enumerate(p) if d&(1<<i)) for i in range(k)]
    groups=[]
    for j in range(k):
        if j and p[j]==(p[j-1]|(1<<(j-1))) and up[j-1]==(up[j]|(1<<j)):
            groups[-1].append(j)
        else:groups.append([j])
    return groups
CLIP=6
def shape(p,k):
    groups=groups_of(p,k)
    rep=sum([g[:CLIP] for g in groups],[])
    if len(rep)==k:return canonical(p,k),k
    m=len(rep)
    return canonical(relabel(p,rep+list(range(k,len(p)))),m),m

def poly_slacks(pred,k,gaps):
    prefix=(1<<k)-1
    pairs=[(a,b) for a in range(k) for b in range(a+1,len(pred)) if not pred[b]&(1<<a)]
    n=len(pred)
    radix=factorial(n).bit_length()+n+2
    unit=(1<<radix)-1
    increments=[[] for _ in pred]
    for j,(a,b) in enumerate(pairs):increments[a].append((1<<b,1<<(radix*j)))
    layer={0:{(0,)*len(gaps):(1,0)}};rows=set()
    for iter_ in range(n+1):
        following={}
        for mask,weights in layer.items():
            if (mask&prefix)==prefix:
                for count,packed in weights.values():
                    row=tuple(count-3*((packed>>(radix*i))&unit) for i in range(len(pairs)))
                    common=0
                    for a in row:common=gcd(a,common)
                    rows.add(tuple(a//(common or 1) for a in row))
            for v,d in enumerate(pred):
                if mask&(1<<v) or d&~mask:continue
                target=following.setdefault(mask | (1<<v),{})
                inc=sum(col for bit,col in increments[v] if mask&bit)
                hits=[i for i,(a,b) in enumerate(gaps) if mask&(1<<a) and not mask&(1<<b) and b!=v]
                require(len(hits)<=1,'overlapping series gaps')
                for h,(c,w) in weights.items():
                    elems=[h]
                    if hits:
                        a=hits[0]
                        elems.append(h[:a]+(h[a]+1,)+h[a+1:])
                    for key in elems:
                        old,rev=target.get(key,(0,0))
                        target[key]=(old+c,rev+w+c*inc)
        layer=following
    return sorted(rows),len(pairs)
def middle(p,k,gaps,half=True):
    if half and len(p)>2*k and not gaps:return True
    n=2*k if half else len(p)
    for x in range(k):
        for y in range(x+1,len(p) if half else k):
            if (p[y]&(1<<x)) or p[y]&~p[x]:continue
            below=[i for i in range(x+1) if (i==x or p[x]&(1<<i)) and not p[y]&~p[i] and not p[y]&(1<<i)]
            after=n-1-bin(p[x]).count('1')-sum(bool(d&(1<<y)) for d in p)
            # A duplicate inserted BETWEEN first two members of its run.
            # It is above y when the second is above y and y precedes/equal first.
            ok=True
            for u,v in gaps:
                dx=bool(p[x]&(1<<u)) # x >= second, or above run
                ahead=dx and not p[y]&~p[u] and not p[y]&(1<<v) and y!=u
                dy=(y==u or bool(p[u]&(1<<y)))
                if 2*int(ahead) < (2 if half else 1)-int(dx)-int(dy):
                    ok=False;break
            if ok and 2*len(below)>=after:return True
    return False
def symbolic_excluded(p,k):
    if structural_exclusion(p,k):return True
    gaps=[(g[0],g[1]) for g in groups_of(p,k) if len(g)==CLIP]
    if middle(p,k,gaps,False):return True
    if not comparison_exclusion(p,k):return False
    if not gaps:return True
    # If two selected gaps might interleave, keep the diagram.
    if any(not p[b[0]]&(1<<a[1]) for a,b in combinations(gaps,2)):return False
    rows,n=poly_slacks(p,k,gaps)
    return any(max(col)<=0 for col in zip(*rows)) or any(dual_search(rows,n))

def closure_automaton(initial, seed_length):
    pending=deque()
    visited=set()
    tested=set()
    largest=0
    for spent,pred in sorted(initial):
        rep,k=shape(pred,seed_length)
        node=(spent,rep,k)
        if node not in visited:
            visited.add(node)
            pending.append(node)
    while pending:
        spent,pred,k=pending.popleft()
        gaps=[(g[0],g[1]) for g in groups_of(pred,k) if len(g)==CLIP]
        require(middle(pred,k,gaps),"a compressed middle survived")
        largest=max(largest,k)
        for extra in range(3-spent):
            for child in prefix_children(pred,k,extra):
                rep,length=shape(child,k+1)
                key=(spent+extra,rep,length)
                if key in tested or key in visited:
                    continue
                tested.add(key)
                if not symbolic_excluded(rep,length):
                    visited.add(key)
                    pending.append(key)
    require((len(visited),len(tested),largest)==(179,4851,15),
            "compressed automaton census")

def charge_two():
    for heads,expected in [(2,[(162,21),(55,1),(7,0)]),(3,[(488,25),(627,8),(208,0)])]:
        table,final,wild=end_layers(4,heads,0,6)
        require(not final and not wild and table==expected,"four private vertices")
    current=set()
    for s,kind,p in third_cases(2,2,2):
        if kind=='w':
            require(comparison_exclusion(p,3,6),"w-only charge-two root")
        elif not structural_exclusion(p,3) and not comparison_exclusion(p,3):
            current.add((s,p))
    require(len(current)==69,"charge-two initial layer")
    expected=[(2231,375),(3272,561),(11225,956),(20629,621),(11565,528),
              (10142,266),(5764,239),(4942,179),(4577,153),(3946,145)]
    for k,counts in enumerate(expected,4):
        children={(s+a,canonical(q,k)) for s,p in current for a in range(3-s)
                  for q in prefix_children(p,k-1,a)}
        current={(s,p) for s,p in children if not structural_exclusion(p,k)
                 and not comparison_exclusion(p,k)}
        require((len(children),len(current))==counts,"charge-two prefix census")
        if 8<=k<=12:
            rest=[p for s,p in current if not slot_exclusion(p,k,2*k)]
            require(len(rest)=={8:430,9:29,10:131,11:0,12:0}[k] and
                    all(deadline_exclusion(p,k,2*k) for p in rest),
                    "finite charge-two deadline profiles")
    closure_automaton(current,13)
    print("charge two: 179 compressed states, 4851 new child tests, 590 finite deadlines; E >= 8")
def bitvertices(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask-=bit
def countfn(pred):
    nums={0:1}
    def count(s):
        if s not in nums:
            nums[s]=sum(count(s^(1<<v)) for v in bitvertices(s) if not pred[v]&s)
        return nums[s]
    return count
@lru_cache(None)
def collar(step,pad,code,edge):
    # Boundary masks of the pure background. Counts ending at a left-collar letter.
    ans=[]
    for state in ((0,2) if step==2 else (0,2,4,6)):
        base=-pad-bin(state).count('1')
        left=[x for x in range(base,0) if not state&(1<<(x-base))]
        core=list(bitvertices(code))
        labels=left+core
        pred=[sum(1<<i for i,y in enumerate(labels) if
                  (x-y>=step if min(x,y)<0 else bool(edge&(1<<(2*y+x)))))
              for x in labels]
        full=(1<<len(labels))-1;count=countfn(pred)
        ans.append(sum(count(full^(1<<v)) for v in range(len(left))
                       if not any(d&(1<<v) for d in pred)))
    return tuple(ans)
@lru_cache(None)
def collar_weights(step,pad,bits,code,edge,other,hedge):
    left=collar(step,pad,code,edge)
    right=collar(step,pad,other,hedge)
    return (sum(v<<(bits*i) for i,v in enumerate(left))*
            sum(v<<(bits*len(left)*i) for i,v in enumerate(right)))
@lru_cache(None)
def shore_masks(step,r):
    return [(s,sum(1<<(r-1-i) for i in bitvertices(s)),tuple(bitvertices(s))) for s in range(1<<(step-1))]
def core_mass(step,pad,p,bits):
    r=len(p);full=(1<<r)-1
    cnt=countfn(p)
    left=[];right=[]
    for s,t,off in shore_masks(step,r):
        if all(not p[v]&~s for v in off):
            e=sum(1<<(2*i+j) for i in off for j in off if p[j]&(1<<i))
            left.append((s,e))
        if all(not p[v]&t for v in bitvertices(full^t)):
            e=sum(1<<(2*i+j) for i in off for j in off if p[r-1-i]&(1<<(r-1-j)))
            right.append((s,e,t))
    return sum(cnt(full^s^t)*collar_weights(step,pad,bits,s,e,u,f)
               for s,e in left for u,f,t in right)

def fast_width(p,step):
    # A four/five antichain is internal or, if it contains an exterior vertex,
    # wholly in an interval of at most step exterior-to-core places on that side.
    # Max size in the full core: split on its last vertex. Memoize intervals of labels.
    @lru_cache(None)
    def width(s):
        if not s:return 0
        i=s.bit_length()-1;r=s^(1<<i)
        return max(width(r),1+width(r&~p[i]))
    return max(step,width((1<<len(p))-1))

def twin_pair(p,step):
    r=len(p);lim=(1<<r)-1
    for i,j in combinations(range(r),2):
        if p[i]!=p[j] or any(bool(d&(1<<i))!=bool(d&(1<<j)) for d in p):continue
        if min(-1,i-step)!=min(-1,j-step) or max(r,i+step)!=max(r,j+step):continue
        return i,j
def check_core(step,p,pad=7,exact_worst=False):
    r=len(p)
    if twin_pair(p,step):return Q(1,2),twin_pair(p,step)
    bits=factorial(r+2*pad+2).bit_length()+1
    tot=core_mass(step,pad,p,bits)
    dim=(2 if step==2 else 4)**2
    mask=(1<<bits)-1; totals=[(tot>>(bits*i))&mask for i in range(dim)]
    require(min(totals)>0 and not tot>>(bits*dim),'collar total packing')
    best=Q(0);win=None
    for d in range(1,r):
        for a in range(r-d):
            b=a+d
            if p[b]&(1<<a):continue
            q=list(p);q[a]|=1<<b
            inv=core_mass(step,pad,q,bits)
            parts=[(inv>>(bits*i))&mask for i in range(dim)]
            require(all(v<=n for v,n in zip(parts,totals)),'reversed extension count')
            if min(3*min(v,n-v)-n for v,n in zip(parts,totals))<=0 and not exact_worst:continue
            bd=min(Q(min(v,n-v),n) for v,n in zip(parts,totals))
            if bd>best:best,win=bd,(a,b)
            if not exact_worst:return best,win
    return best,win
def larger_sample(r,ns):
    seed=7919*r+17
    seen=set()
    def draw():
        nonlocal seed
        seed=(1664525*seed+1013904223)%2**32
        return seed>>12
    while len(seen)<ns:
        p=[];density=12+draw()%44
        for j in range(r):
            down=0
            for i in range(j):
                if draw()%100<density:down|=(1<<i)|p[i]
            p.append(down)
        p=tuple(p)
        if fast_width(p,2)==4 and p not in seen:
            seen.add(p);yield p
def full_peak(step,p):
    less=island_order(step,p);r=len(p)
    pairs=[(i,j) for i in range(-50,r+51) for j in range(i+1,max(r,i+step)) if not less(i,j)]
    mod,counts=island_bulk_counts(step,p,pairs,-55,r+56)
    total=counts[0]
    lo=Q(0);hi=Q(1)
    for _ in range(44):
        mid=(lo+hi)/2
        if sum(c*mid**i for i,c in enumerate(mod))>0:hi=mid
        else:lo=mid
    powers=[mid**i for i in range(len(mod)-1)]
    val=lambda v:sum(c*q for c,q in zip(v,powers))
    approximate=val(total)
    best=0;witness=None
    for ab,v in zip(pairs,counts[1:]):
        w=[n-k for n,k in zip(total,v)]
        tests=(v,w)
        pred=min(val(q) for q in tests)*10**6//approximate
        if pred+1<best:
            require(any(field_sign([10**6*k-best*n for k,n in zip(q,total)],mod)<0 for q in tests),'peak dominance')
            continue
        def ok(b):
            return all(field_sign([10**6*k-b*n for k,n in zip(q,total)],mod)>=0 for q in tests)
        while not ok(pred):pred-=1
        while ok(pred+1):pred+=1
        if pred>best:best=pred;witness=ab
    # Far pure pairs have the universal upper bounds from the long collars below 1/3.
    require(best*3>10**6,'positive peak')
    return best,witness
def screens(s,p,upper):
    if twin_pair(p,s):return 500000>=upper
    bits=factorial(len(p)+16).bit_length()+1
    tot=core_mass(s,7,p,bits);dim=(2 if s==2 else 4)**2
    mask=(1<<bits)-1;totals=[(tot>>(i*bits))&mask for i in range(dim)]
    for d in range(1,len(p)):
        for a in range(len(p)-d):
            b=a+d
            if p[b]&(1<<a):continue
            q=list(p);q[a]|=1<<b
            v=core_mass(s,7,q,bits)
            if all(10**6*min((v>>(i*bits))&mask,n-((v>>(i*bits))&mask))>=upper*n for i,n in enumerate(totals)):return True
    return False
def one_way(n):
    j=n//2-1
    def steps(rank,state):
        if state:return [(rank-1,0)]
        return [(rank,0)]*int(rank<n)+[(rank+1,1)]*int(rank+1<n)
    paths={(0,0,0):(1,0,0,0)}
    for t in range(2*n):
        dest={}
        for (a,s,v),z in paths.items():
            b=t-a
            for side in (0,1):
                for i,state in steps((a,b)[side],(s,v)[side]):
                    if side and a-s<=i-2:continue
                    key=(a,s,state) if side else (a+1,state,v)
                    rev=(side==0 and i==j+1 and a-s==j,
                         side==1 and i==j+1 and b-v==j,
                         side==1 and i==j and (j>=a-s and not (s and j==a)))
                    old=dest.get(key,(0,0,0,0))
                    dest[key]=(old[0]+z[0],)+tuple(old[c+1]+(z[0] if hit else z[c+1]) for c,hit in enumerate(rev))
        paths=dest
    val=paths[n,0,0]
    return [Q(v,val[0]) for v in val[1:]]
def span7():
    stat=Counter(); oriented=0
    for rows in periodic_rules(3,7):
        if max(rows).bit_length()!=8 or rows!=min(rows,rows[1:]+rows[:1],rows[2:]+rows[:2]):continue
        if band_width(rows)!=4:continue
        ans=periodic_balanced(rows,7,(5,15,42))
        require(ans is not None,'period-three span seven')
        stat[ans[0]]+=1; oriented+=len({rows,rows[1:]+rows[:1],rows[2:]+rows[:2]})
    require((oriented,dict(stat))==(8539,{5:2807,15:42}),'span seven census')
    print('period 3 span exactly 7: 8539 labelled, 2849 rotation classes')
def frontier(h):
    m=(1<<24)*h**3
    s=h
    for _ in range(h-1):
        H=(h-1)*s+h
        padding=h*(2*H+2)
        F=h*((4096*h*m*m)**2+8192*m*m*padding)
        require(F>=2*padding and F%h==0 and F>=(4096*h*m*m)**2 and F>=8192*m*m*padding,'ordinary loss allowances')
        s=h*F
    return (h-1)*s+h

def final_island_checks():
    number=0
    weakest={2:Q(1),3:Q(1)}
    for p in natural_posets(7):
        if fast_width(p,2)!=4:
            continue
        number+=1
        for step in (2,3):
            bound,pair=check_core(step,p)
            require(pair is not None and 3*bound>1,"seven-label boundary certificate")
            weakest[step]=min(weakest[step],bound)
            if bound*10**6<391852 and not screens(step,p,391852):
                require(full_peak(step,p)[0]>=391852,"seven-label minimum peak")
    require(number==45369 and weakest=={2:Q(15071,45209),3:Q(903850,2711441)},
            "seven-label census")
    seven=(0,0,0,1,4,15,4)
    require(full_peak(3,seven)==(391852,(1,2)) and
            island_bulk_counts(3,seven,[(1,2)],-3,10)[1]==
            [(31605,37464,49973,14438),(19233,22791,30326,8757)],
            "seven-label extremal witness")
    for r in range(8,13):
        for p in larger_sample(r,96):
            for s in (2,3):
                if not screens(s,p,409691):
                    require(full_peak(s,p)[0]>=409690,"larger island peak")
    example=(0,1,0,1,0,23,5,95)
    require(full_peak(2,example)==(409690,(1,3)) and
            (1,3) in island_balanced_pairs(2,example),"minimum in the larger sample")
    print("seven-label minimum peak in [391852,391853)/1000000")
    print("islands: 45369 seven-label cores per background; 960 larger tests, minimum in [409690,409691)/1000000")

def coordinate_checks():
    # Check direct order membership and the first-hole count in the new coordinates.
    for a,b,c,mask in product(range(3),range(3),range(3),range(16)):
        state=(a,b,c,mask)
        f,g=alt_heads(state)
        for t in (-1,0,1,2):
            occupied=[i//2 < (f[(i//2)%4] if i%2==0 else g[(i//2+t)%4]-t)
                      for i in range(-16,40)]
            require(alt_frag(state,t)==sum(not x and y for x,y in zip(occupied,occupied[1:])),
                    "staggered four-front fragmentation")
            require(all(abs(alt_frag(state,t)-alt_frag(target,t))<=1
                        for target in alt_moves(state)), "alternating interface")
    for h,b,c in product(range(-8,9),range(5),range(5)):
        odd=(0,1+3*b,2+3*c)
        occ=[i//2 < (h if i%2==0 else odd[(i//2)%3]) for i in range(-24,40)]
        require(asym_frag(h,b,c)==sum(not x and y for x,y in zip(occ,occ[1:])),
                "asymmetric four-front fragmentation")
    # Independently recover collar bytes by the full rank-layer enumeration.
    for s,p in [(2,(0,1,0,1,0,23,5,95)),(3,(0,0,0,1,4,15,4))]:
        pad=7
        bits=factorial(len(p)+2*pad+2).bit_length()+1
        full=core_mass(s,pad,p,bits)
        q=list(p);q[1]|=4
        hit=core_mass(s,pad,q,bits)
        rows=Band(max(s-1,len(p)-1),island_order(s,p)).bridges(-pad,len(p)+pad,[(1,2)])
        # Reflection can permute the four possible right boundary labels.
        mask=(1<<bits)-1
        require(sorted((v[0],v[1]) for _,_,v in rows)==sorted(
            ((full>>(bits*i))&mask,(hit>>(bits*i))&mask) for i in range(len(rows))),
            "independent collar count")
    # Within each threshold component every prescribed large displacement is reachable.
    for h in (3,4,6):
        for cut in (5,11):
            arc=[[h if i==j else (j-i)%h + h*(2 if i//2==j//2 else
                    (0 if i//2<j//2 else cut*3)) for j in range(h)] for i in range(h)]
            for k in range(h):
                for i in range(h):
                    for j in range(h):
                        arc[i][j]=min(arc[i][j],arc[i][k]+arc[k][j])
            reach=[[i==j or arc[i][j]<=3*h for j in range(h)] for i in range(h)]
            for k in range(h):
                for i in range(h):
                    for j in range(h):
                        reach[i][j]|=reach[i][k] and reach[k][j]
            for i,j in product(range(h),repeat=2):
                require((arc[i][j]-(j-i))%h==0 and
                        (not (reach[i][j] and reach[j][i]) or arc[i][j]<=3*h*h),
                        "component diameter")
                if i//2!=j//2:
                    moved=arc[i][j]+((j//2)-(i//2))*h*cut
                    # In this illustration backward arcs may traverse up to two group steps.
                    require(moved>0,"forward topological reindexing")

def differential_chart_check():
    cases=[c for L in range(4,15) for c in centered_cases(L,{4:25,6:19,8:19,10:19,12:21,14:21}.get(L,0))]
    total=0
    for hidx in range(33):
        case=cases[(len(cases)-1)*hidx//32]
        rule=chart_masks(*case)
        band=Band(max(rule).bit_length()-1,lambda i,j:j>i and not rule[i%2]&(1<<(j-i)),2)
        graph=ChartGraph(*case)
        r=1+2*((case[0]//2)%2)
        strands=(0,r,2,4-r)
        expected=[{} for _ in graph.nodes]
        for axis,edges in enumerate(graph.edges):
            for i,j in edges:
                expected[i][axis]=j
        good=set(graph.good)
        states=[]
        for a,b,z in graph.nodes:
            heads=(0,4*a+r,4*z+2,4*(z+b)+4-r)
            low=min(heads)
            state=sum(1<<(v-low) for v in range(low,max(heads)) if v<heads[strands.index(v%4)])
            states.append((heads,low,state))
        for i,(heads,low,state) in enumerate(states):
            step=band.steps((low+bin(state).count('1'))%2,state)
            out={strands.index((low+d)%4):s for d,s in step}
            require(out.keys()==expected[i].keys(),"independent available heads")
            for axis,s in out.items():
                j=expected[i][axis]
                require(states[j][2]==s,"independent target ideal")
                b=heads[axis]
                hit=b%2 and b-1>=low and not state&(1<<(b-1-low))
                require(bool(hit)==((i,j) in good),"independent emission mark")
        total+=len(graph.nodes)
    return total


def additional_checks():
    print("independent first-hole/four-front states",differential_chart_check())
    coordinate_checks()
    for n,row in ((8,(255130,255130,235529)),(16,(272908,272908,116914)),
                  (32,(275159,275159,50815)),(64,(275937,275937,20118)),
                  (128,(276228,276228,7547))):
        require(tuple(v*10**6//1 for v in one_way(n))==row,"one-way ballot control")
    from math import comb
    for n in range(1,10):
        for barrier in range(4):
            layer={0:1}
            for k in range(2*n):
                nxt={}
                for z,m in layer.items():
                    for y in (z-1,z+1):
                        if y>=-barrier:
                            nxt[y]=nxt.get(y,0)+m
                layer=nxt
                for y in range(-barrier,k+2):
                    if (k+1+y)%2:continue
                    j=(k+1+y)//2
                    def binom(q):
                        return comb(k+1,q) if 0<=q<=k+1 else 0
                    require(layer.get(y,0)==binom(j)-binom(j+barrier+1),
                            "reflection at the one-way wall")
    bound=frontier(36)
    require(len(str(bound))==1226 and str(bound).startswith('7355583648258433280143986'),
            "finite period-three frontier")
    print("one-way unbounded counterexample; period-three span frontier has 1226 digits")

if __name__=="__main__":
    main()
    asymmetric_checks()
    algebraic_islands()
    chart_checks()
    new_chart_checks()
    charge_two()
    span7()
    additional_checks()
    final_island_checks()
    print("PASS all finite certificates")

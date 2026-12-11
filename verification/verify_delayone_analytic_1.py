"""Exact finite checks for delay-one roots, fork obstructions, and two-head inequalities."""

import argparse
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


class ChainTails:
    """A marked poset with disjoint terminal chains attached above sets of marks."""

    def __init__(self, predecessors, tails):
        self.names = tuple(predecessors)
        self.bit = {name: 1 << i for i, name in enumerate(self.names)}
        self.full = (1 << len(self.names)) - 1
        self.pred = tuple(self.mask(predecessors[name]) for name in self.names)
        self.tails = tuple((length, self.mask(parents)) for length, parents in tails)
        if any(not isinstance(length, int) or length < 0 for length, _ in self.tails):
            raise ValueError("tail lengths must be nonnegative integers")

    def mask(self, names):
        result = 0
        for name in names:
            result |= self.bit[name]
        return result

    def weight(self, extra=()):
        pred = list(self.pred)
        for before, after in extra:
            pred[self.names.index(after)] |= self.bit[before]

        @lru_cache(None)
        def visit(ideal):
            if ideal == self.full:
                return Fraction(1)
            missing = self.full ^ ideal
            rate = bin(missing).count("1") + sum(
                length for length, parents in self.tails if parents & missing
            )
            total = Fraction(0)
            for i, needed in enumerate(pred):
                bit = 1 << i
                if bit & missing and not (needed & missing):
                    total += visit(ideal | bit)
            return total / rate

        return visit(0)

    def inversions(self, order):
        base = self.weight()
        require(base > 0, "inconsistent poset")
        return {(a, b): self.weight(((b, a),)) / base
                for a, b in combinations(order, 2)}

    def integer_extensions(self, extra=()):
        """Count by shuffling each newly released chain with the residual word."""
        pred = list(self.pred)
        for before, after in extra:
            pred[self.names.index(after)] |= self.bit[before]

        @lru_cache(None)
        def count(ideal):
            if ideal == self.full:
                return 1
            total = 0
            for i, needed in enumerate(pred):
                bit = 1 << i
                if ideal & bit or needed & ~ideal:
                    continue
                following = ideal | bit
                size = len(pred) - bin(following).count("1")
                size += sum(length for length, parents in self.tails if parents & ~following)
                shuffles = 1
                for length, parents in self.tails:
                    if parents & ~ideal and not (parents & ~following):
                        shuffles *= comb(size + length, length)
                        size += length
                total += shuffles * count(following)
            return total

        # Tails without prerequisites are free already in the initial state.
        size = len(pred) + sum(length for length, parents in self.tails if parents)
        free = 1
        for length, parents in self.tails:
            if not parents:
                free *= comb(size + length, length)
                size += length
        return free * count(0)


def fork_gate(m, k, sizes, gates):
    """Each gate (source, arm, position) adds one relation. Arms are zero-based."""
    if m not in (2, 3) or k < 1 or k + m - 1 > 4:
        raise ValueError("invalid head or arm count")
    if len(sizes) != k + m - 1 or any(size < 1 for size in sizes):
        raise ValueError("one positive size per arm is required")
    heads = tuple("u" + str(i) for i in range(1, m + 1))
    private = tuple("z" + str(i) for i in range(1, k + 1))
    starts = private + heads[1:]
    pred = {"b": (), "w": ()}
    pred.update((name, ("b",)) for name in heads)
    pred.update((name, ("u1", "w")) for name in private)
    added = {}
    for source, arm, position in gates:
        if not (0 <= arm < len(sizes) and 2 <= position <= sizes[arm]):
            raise ValueError("invalid gate destination")
        if source not in heads + private:
            raise ValueError("invalid gate source")
        added.setdefault((arm, position), []).append(source)
    tails = []
    for i, (start, length) in enumerate(zip(starts, sizes)):
        previous = start
        depth = max((j for arm, j in added if arm == i), default=1)
        for j in range(2, depth + 1):
            point = "{}_{}".format(start, j)
            pred[point] = (previous, "w") + tuple(added.get((i, j), ()))
            previous = point
        tails.append((length - depth, (previous, "w")))
    return ChainTails(pred, tails)


def check_fork():
    model = fork_gate(2, 3, (171, 81, 38, 110), (("u2", 0, 4),))
    order = ("b", "w", "u1", "u2", "z1", "z2", "z3")
    probs = model.inversions(order)
    require(all(3 * p < 1 for p in probs.values()), "local fork obstruction failed")
    count = model.integer_extensions()
    for (a, b), p in probs.items():
        require(model.integer_extensions(((b, a),)) == p * count,
                "integer fork count disagrees on " + repr((a, b)))
    require(max(probs.values()) == probs["u2", "z1"] == Fraction(101070120, 304536791)
            and probs["z1", "z2"] == Fraction(39260520603, 118722496676)
            and probs["z2", "z3"] == Fraction(38, 119),
            "incorrect maximum fork inversion")
    w_first = probs["b", "w"]
    den = 1 / w_first
    t = (den - 3) / 2
    p = (den * probs["u1", "u2"] - t) / 3
    require((w_first/(1-w_first), p, t) == (
        Fraction(796159960, 1944671159), Fraction(6054145, 19903999),
        Fraction(352351239, 1592319920)), "incorrect fork root parameters")
    other = model.weight((("z1_2", "z2"),)) / model.weight()
    require(other == Fraction(126281795618495, 283093793323922)
            and other*count == model.integer_extensions((("z1_2", "z2"),))
            and 8*min(other, 1-other) > 3, "incorrect deeper witness")
    print("403-point fork: maximum local inversion", max(probs.values()),
          "deeper comparison", other)


def check_small_counts():
    # Independently expand a small gated example, then count integer extensions.
    compact = fork_gate(2, 2, (4, 2, 3), (("u2", 0, 3),))
    parents = list(compact.pred)
    for length, mask in compact.tails:
        for _ in range(length):
            parents.append(mask)
            mask = 1 << (len(parents) - 1)

    def extensions(extra=()):
        pred = parents[:]
        for a, b in extra:
            pred[compact.names.index(b)] |= compact.bit[a]
        full = (1 << len(pred)) - 1

        @lru_cache(None)
        def suffix(used):
            if used == full:
                return 1
            return sum(suffix(used | (1 << i)) for i, p in enumerate(pred)
                       if not (used & (1 << i)) and not (p & ~used))

        return suffix(0)

    total, weight = extensions(), compact.weight()
    for a, b in combinations(compact.names, 2):
        event = ((b, a),)
        require(total * compact.weight(event) == extensions(event) * weight,
                "direct integer DP disagrees on " + repr(event))


def check_bounds():
    F = Fraction
    p, t = F(2, 7), F(3, 14)
    v = (3 + 2*t) / (9 + 15*t)
    require(9*((1-p)*(1-v)-t)*(1+v)-(3+2*t) == F(17, 722),
            "two-private threshold")
    p, t = F(3, 10), F(11, 50)
    d, den = 1-p, 3+2*t
    y = F(27, 100)
    x = 1-t/d-y
    require(p*(1-p) < t and 4*t/3 < p < F(1, 3)-t/9
            and 9*d*max(x*(1+y), y*(1+x)) < den
            and 3*(3+5*t)*y < den, "two-private relaxation")
    require(1-6*F(3, 16)+4*F(3, 16)**2 > 0
            and 23*F(3, 16)-17*F(3, 16)**2 > 3, "larger ideal constants")

    orders = list(permutations((1, 2, 3)))
    coeffs = [2*(3*int(o.index(2) < o.index(1))-1)
              + 3*int(o.index(3) < o.index(2))-1 for o in orders]
    require(coeffs == [-3, 0, 3, 3, 0, 6], "one-head class coefficients")
    for pair, mean in zip(combinations((1, 2, 3), 2), (0, 0, F(9, 2))):
        group = [v for o, v in zip(orders, coeffs) if set(o[:2]) == set(pair)]
        require(sum(group) == len(group)*mean, "two-head class coefficients")
    require(sum(coeffs) == 9, "three-head class coefficient")

    r, rho = F(9, 25), F(129, 1000)
    mu = r+rho
    s = (F(8, 25), F(9, 50), F(7, 50))
    b, c = 1+2*r+3*rho, 1+3*r+6*rho
    require(sum(s) == 1-r and ((2-mu)/3)**3 < rho <= r*r
            and mu < F(1, 2) and mu >= r*19/18, "exterior scalar checks")
    for j in range(3):
        i, k = [a for a in range(3) if a != j]
        require(3*s[j]*(1+s[i]+s[k]+2*s[i]*s[k]) < 1+mu, "head prefixes")
        for i in range(j):
            k = 3-i-j
            require(3*s[j]*(b+c*s[k]) < 1+mu, "exterior prefixes")

    for count, limit, ordinary_n, marked_n in [
            (3, F(115, 324), 26, 20), (4, F(250, 729), 82, 64)]:
        horizon = count-1
        for n, root in [(ordinary_n, F(0)), (marked_n, F(117, 400))]:
            error = horizon / (4*(n-horizon)*(1+root))
            require(limit-error >= F(1, 3), "opposite-end threshold")


def check_ends():
    pred = {"b": (), "w": (), "u1": ("b",), "u2": ("b",), "u3": ("b",),
            "x": ("u1", "w")}
    cap = ChainTails(pred, ((30, ("x",)), (13, ("u2", "w")), (5, ("u3", "w"))))
    inv = cap.inversions(("b", "w", "u1", "u2", "u3"))
    bound = Fraction(20216, 60791)
    inflation = Fraction(1250, 1249)
    require(max(inv.values()) == bound and 3*bound*inflation < 1,
            "two-ended marked comparisons")
    prob = cap.weight((("x", "u2"),)) / cap.weight()
    require(min(prob, 1-prob) > Fraction(39, 100)
            and Fraction(39, 100) / inflation > Fraction(1, 3),
            "ambient witness in the coupled family")
    for fork in (False, True):
        for length in (2, 5):
            pred = {"c1": (), "g": (), "h": ()}
            if fork:
                pred.update({"y": (), "g": ("y",), "h": ("y",)})
            for i in range(2, length+1):
                pred["c"+str(i)] = ("c"+str(i-1),)
            pred["d"] = ("c"+str(length), "g")
            pred["e"] = ("c"+str(length), "g", "h")
            poset = ChainTails(pred, ())
            base = poset.weight()
            total = base * factorial(len(pred))
            marked = poset.weight((("e", "d"),)) * factorial(len(pred))
            if fork:
                m = 2*comb(length+3, 3)
                n = 2*m+comb(length+2, 2)
            else:
                m = (length+1)*(length+2)
                n = (length+1)*(2*length+5)
            require((total, marked) == (n, m), "connected cap counts")


def sizes_from_arg(value):
    sizes = tuple(int(x) for x in value.split(","))
    if not sizes or min(sizes) < 1:
        raise argparse.ArgumentTypeError("sizes must be positive")
    return sizes


def sweep(args):
    m, k = args.heads, args.private
    heads = tuple("u"+str(i) for i in range(1, m+1))
    private = tuple("z"+str(i) for i in range(1, k+1))
    if k+m-1 > 4 or args.depth < 2:
        raise ValueError("width-four cover or gate-depth constraint violated")
    profiles = (product(args.grid, repeat=k+m-1) if args.grid else args.sizes)
    tested = hits = 0
    for sizes in profiles:
        if len(sizes) != k+m-1:
            raise ValueError("expected k private lengths followed by m-1 rival lengths")
        options = [(source, i, j)
                   for i, start in enumerate(private + heads[1:])
                   for j in range(2, min(args.depth, sizes[i])+1)
                   for source in heads + private
                   if source != start and not (i < k and source == "u1")]
        for number in range(args.gates+1):
            for gates in combinations(options, number):
                model = fork_gate(m, k, sizes, gates)
                base = model.weight()
                tested += 1
                ordered = ("b", "w") + heads
                if any(3*model.weight(((v, u),)) >= base
                       for u, v in combinations(ordered, 2)):
                    continue
                order = ordered + private
                probs = model.inversions(order)
                if all(3*p < 1 or 3*p > 2 for p in probs.values()):
                    hits += 1
                    print("LOCAL HIT", sizes, gates, "inversions",
                          [(pair, str(p)) for pair, p in probs.items() if p], flush=True)
    print("Gate profiles tested", tested, "local obstructions", hits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command")
    search = commands.add_parser("sweep", help="finite shared-gate probe for Mac #1")
    search.add_argument("--heads", type=int, choices=(2, 3), required=True)
    search.add_argument("--private", type=int, choices=(1, 2, 3), required=True)
    search.add_argument("--depth", type=int, default=4)
    search.add_argument("--gates", type=int, choices=(0, 1, 2), default=1)
    group = search.add_mutually_exclusive_group(required=True)
    group.add_argument("--sizes", type=sizes_from_arg, action="append")
    group.add_argument("--grid", type=sizes_from_arg)
    args = parser.parse_args()
    if args.command == "sweep":
        sweep(args)
        return
    check_small_counts()
    check_fork()
    check_bounds()
    check_ends()
    print("PASS")


if __name__ == "__main__":
    main()

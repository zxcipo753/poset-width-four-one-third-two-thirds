"""Exact bulk and optional fixed-boundary certificates for additive width four."""
from argparse import ArgumentParser
from collections import deque
from fractions import Fraction


def require(condition, message):
    if not condition:
        raise ValueError(message)


def valid(params):
    if len(params) != 3 or any(a < 4 + r or a % 4 != r
                               for r, a in enumerate(params, 1)):
        return False
    a, b, c = params
    return b <= 2 * min(a, c) and abs(a - c) <= b


def triples(cutoff):
    for m in range(5, cutoff, 2):
        for middle in range(6, 2 * m + 1, 4):
            for other in range(m + 2, m + middle + 1, 4):
                yield (m, middle, other) if m % 4 == 1 else (other, middle, m)


def transitions(state, params):
    """An edge stores its next state, emitted offset and inversion of its predecessor."""
    thresholds = (0, *params)
    for j, offset in enumerate(state):
        if any(offset + 4 - d > thresholds[(j - i) % 4]
               for i, d in enumerate(state) if i != j):
            continue
        updated = list(state)
        updated[j] += 4
        base = min(updated)
        following = tuple(updated[(base + r) % 4] - base for r in range(4))
        yield following, offset, int(offset - 1 >= state[(j - 1) % 4])


def graph(params):
    require(valid(params), "invalid Apery triple")
    flat = (0, 1, 2, 3)
    numbers = {flat: 0}
    pending = deque([flat])
    edges = []
    while pending:
        state = pending.popleft()
        row = []
        for following, offset, hit in transitions(state, params):
            if following not in numbers:
                numbers[following] = len(numbers)
                pending.append(following)
            row.append((numbers[following], offset, hit))
        edges.append(tuple(row))
    return tuple(numbers), edges


def normalize(vector, bits=76):
    shift = max(0, max(vector).bit_length() - bits)
    if shift:
        return [max(1, v >> shift) for v in vector]
    return vector


def bounds(vector, image):
    """Exact Collatz--Wielandt endpoints without per-row rational reduction."""
    lo_n, lo_d = hi_n, hi_d = image[0], vector[0]
    for n, d in zip(image, vector):
        if n * lo_d < lo_n * d:
            lo_n, lo_d = n, d
        if n * hi_d > hi_n * d:
            hi_n, hi_d = n, d
    return Fraction(lo_n, lo_d), Fraction(hi_n, hi_d)


def apply(rows, vector):
    return [sum(vector[j] for j in row) for row in rows]


def bulk_certificate(edges, max_steps, tilt):
    """Compare an ordinary lower PF bound with a tilted upper PF bound."""
    p, q = tilt.numerator, tilt.denominator
    require(0 < p < q, "tilt must lie strictly between zero and one")
    ordinary = [tuple(j for j, _, _ in row) for row in edges]
    missed = [tuple(j for j, _, hit in row if not hit) for row in edges]
    hits = [tuple(j for j, _, hit in row if hit) for row in edges]
    ordinary_weight, hit_weight = q**3, p**3
    v = w = [1 << 72] * len(edges)
    margin = 1 - Fraction(19*(q-p), 5000*p)
    check = 1
    for step in range(1, max_steps + 1):
        next_v = apply(ordinary, v)
        next_w = [ordinary_weight * a + hit_weight * b
                  for a, b in zip(apply(missed, w), apply(hits, w))]
        if step == check or step == max_steps:
            lower = bounds(v, next_v)[0]
            upper = bounds(w, next_w)[1]
            if upper < margin * p * q**2 * lower:
                return step, lower, upper
            check = max(check + 1, (3 * check + 1) // 2)
        v, w = normalize(next_v), normalize(next_w)
    return None


def boundary_certificate(states, edges, padding):
    """All boundary pairs, streamed one starting state at a time."""
    skips = [sum(d // 4 for d in state) for state in states]
    h = max(max(s) for s in states)
    start, end = -h - padding, h + 2 + padding
    low, high = Fraction(1), Fraction(0)
    for start_index in range(len(states)):
        paths = {start_index: (1, 0)}
        for rank in range(start, end):
            following = {}
            for i, (total, wins) in paths.items():
                base = rank - skips[i]
                for j, offset, hit in edges[i]:
                    add = total if hit and base + offset == 1 else wins
                    a, b = following.get(j, (0, 0))
                    following[j] = a + total, b + add
            paths = following
        require(len(paths) == len(states), "unreachable pair of boundary ideals")
        for total, wins in paths.values():
            require(0 <= wins <= total and total > 0, "bad boundary counts")
            value = Fraction(wins, total)
            low, high = min(low, value), max(high, value)
    return low, high


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--triple", nargs=3, type=int, metavar=("A1", "A2", "A3"))
    parser.add_argument("--shard", type=int, default=0)
    parser.add_argument("--shards", type=int, default=1)
    parser.add_argument("--steps", type=int, default=2048)
    parser.add_argument("--tilt", type=Fraction, default=Fraction(15, 16))
    parser.add_argument("--boundary", type=int, metavar="PADDING")
    args = parser.parse_args()
    require(0 <= args.shard < args.shards and args.steps > 0, "invalid run limits")
    require(args.boundary is None or (args.triple and args.boundary >= 0),
            "boundary mode takes one triple and nonnegative padding")
    if args.triple:
        require(args.shards == 1 and valid(args.triple), "invalid single-triple request")
        jobs = [tuple(args.triple)]
    else:
        jobs = (a for i, a in enumerate(triples(CUTOFF)) if i % args.shards == args.shard)
    count = failures = 0
    for params in jobs:
        states, edges = graph(params)
        count += 1
        if args.boundary is not None:
            low, high = boundary_certificate(states, edges, args.boundary)
            passed = Fraction(1, 3) <= low <= high <= Fraction(2, 3)
            result = f"boundary [{low}, {high}]"
        else:
            cert = bulk_certificate(edges, args.steps, args.tilt)
            passed = cert is not None
            if passed:
                step, lower, upper = cert
                result = f"PF step={step} ordinary>={lower} tilted<={upper}"
            else:
                result = "unresolved at the requested tilt and iteration limit"
        failures += int(not passed)
        print("PASS" if passed else "OPEN", *params, f"states={len(states)}", result, flush=True)
    print(f"SUMMARY checked={count} open={failures} shard={args.shard}/{args.shards}")
    require(failures == 0, "one or more cases remain open")


CUTOFF = 15

if __name__ == "__main__":
    main()

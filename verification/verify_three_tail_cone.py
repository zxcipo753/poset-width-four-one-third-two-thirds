"""Exact one-ended 3-semiorder cap tests, using only Python 3.9's stdlib.

cone takes four prefix counts in A,B,C,D order. cap takes a JSON list of
predecessor lists on the naturally labelled vertices 1,...,c (c >= 2).
Cover predecessors suffice. For j > c the strict predecessors are 1,...,j-3.
Absorb any nonstandard tail comparisons into the finite cap before using it.
"""

import argparse
import json
import sys
from fractions import Fraction
from functools import lru_cache


def field(coefficients):
    """Integer polynomial at t, reduced modulo t^4+3t^3+t^2+t-1."""
    p = list(coefficients)
    while len(p) > 4:
        a = p.pop()
        for j, factor in enumerate((1, -1, -1, -3), len(p) - 4):
            p[j] += a * factor
    return tuple(p + [0] * (4 - len(p)))


def combination(weights, vectors):
    return tuple(sum(a * v[j] for a, v in zip(weights, vectors))
                 for j in range(4))


ZERO = (0, 0, 0, 0)
RIGHT = (field([1]), field([0, 1, 1]), field([0, 0, 2, 1]), field([0, 1]))
TRANSFER = ((1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (1, 0, 0, 0))


@lru_cache(maxsize=256)
def sign(p):
    if p == ZERO:
        return 0
    lo, hi = Fraction(9, 20), Fraction(11, 24)
    while True:
        lower = sum(a * (lo if a >= 0 else hi)**j for j, a in enumerate(p))
        upper = sum(a * (hi if a >= 0 else lo)**j for j, a in enumerate(p))
        if lower > 0:
            return 1
        if upper < 0:
            return -1
        mid = (lo + hi) / 2
        if (((mid + 3) * mid + 1) * mid + 1) * mid > 1:
            hi = mid
        else:
            lo = mid


def cone_slacks(counts):
    if len(counts) != 4 or min(counts) < 0 or not any(counts):
        raise ValueError("give four nonnegative prefix counts with positive sum")
    a = field([0, 0, 0, 2, 1])
    b = field([0, 0, 0, 1, 2])
    reward = (combination((1, 1), (a, b)), b, ZERO, b)
    col = tuple(combination((1, -3), (r, v)) for r, v in zip(RIGHT, reward))
    slacks = []
    for depth in range(4):
        slacks.append(combination(counts, col))
        col = tuple(combination(row, col) for row in TRANSFER)
    return slacks


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def prefix_mask(size):
    return (1 << size) - 1


def state_masks(size):
    return (prefix_mask(size),
            prefix_mask(size - 1) | (1 << size),
            prefix_mask(size - 1) | (1 << (size + 1)),
            prefix_mask(size - 2) | (1 << (size - 1)) | (1 << size))


def requirements(cap, total):
    if not isinstance(cap, list) or len(cap) < 2:
        raise ValueError("expected a JSON list for at least two cap vertices")
    pred = []
    for j, row in enumerate(cap):
        if not isinstance(row, list):
            raise ValueError("expected a list of predecessors at each vertex")
        mask = 0
        for x in row:
            if type(x) is not int or not 1 <= x <= j:
                raise ValueError("predecessors must have smaller one-based labels")
            mask |= (1 << (x - 1)) | pred[x - 1]
        pred.append(mask)
    pred.extend(prefix_mask(j - 2) for j in range(len(cap), total))
    return pred


def audit(cap):
    c = len(cap)
    if c < 2:
        raise ValueError("absorb two vertices into the cap before testing")
    s = c + 2
    last_rank = s + 5
    pred = requirements(cap, last_rank + 2)
    full = prefix_mask(len(pred))

    def available(mask):
        return [j for j in bits(full ^ mask) if not (pred[j] & ~mask)]

    layers = [{0: 1}]
    for rank in range(last_rank):
        following = {}
        for mask, count in layers[-1].items():
            choices = available(mask)
            if len(choices) > 4:
                raise ValueError("cap exceeds width four")
            for j in choices:
                target = mask | (1 << j)
                following[target] = following.get(target, 0) + count
        layers.append(following)
        if rank + 1 == s:
            if set(following) != set(state_masks(s)):
                raise ValueError("unexpected homogeneous states at the seam")
            counts = [following[mask] for mask in state_masks(s)]
            slacks = cone_slacks(counts)
            for d, value in enumerate(slacks):
                if sign(value) <= 0:
                    return {"balanced_pair": [s + d + 2, s + d + 3],
                            "prefix_counts": counts, "tail_slack": value}

    # Count each early inversion when its larger label is emitted first.
    # Both labels are present in every terminal ideal at last_rank.
    pending = [0] * len(pred)
    for j in range(s + 3):
        pending[j] = prefix_mask(min(j, s + 1)) & ~pred[j]
    inversions = {}
    suffix = dict(zip(state_masks(last_rank), RIGHT))
    if set(suffix) != set(layers[-1]):
        raise ValueError("unexpected terminal ideals")
    for layer in reversed(layers[:-1]):
        prev = {}
        for mask, ways in layer.items():
            tails = []
            for j in available(mask):
                tail = suffix[mask | (1 << j)]
                tails.append(tail)
                missing = pending[j] & ~mask
                if missing:
                    weight = tuple(ways * a for a in tail)
                    for i in bits(missing):
                        pair = (i + 1, j + 1)
                        old = inversions.get(pair, ZERO)
                        inversions[pair] = tuple(a + b for a, b in zip(old, weight))
            prev[mask] = tuple(map(sum, zip(*tails)))
        suffix = prev
    denominator = suffix[0]
    for pair, numerator in sorted(inversions.items()):
        low = combination((3, -1), (numerator, denominator))
        high = combination((2, -3), (denominator, numerator))
        if sign(low) >= 0 and sign(high) >= 0:
            return {"balanced_pair": pair, "prefix_counts": counts,
                    "inversion_numerator": numerator, "denominator": denominator}
    return {"all_one_ended_pairs_strictly_unbalanced": True, "prefix_counts": counts}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    cone = commands.add_parser("cone", help="test the homogeneous tail only")
    cone.add_argument("counts", nargs=4, type=int)
    cap = commands.add_parser("cap", help="test all pairs for a canonical graft")
    cap.add_argument("file", help="JSON predecessor lists, or - for standard input")
    args = parser.parse_args()
    try:
        if args.command == "cone":
            slacks = cone_slacks(args.counts)
            output = {"in_cone": all(sign(p) > 0 for p in slacks), "slacks": slacks}
        else:
            if args.file == "-":
                data = json.load(sys.stdin)
            else:
                with open(args.file, encoding="utf-8") as source:
                    data = json.load(source)
            if not isinstance(data, list):
                raise ValueError("expected a JSON list of predecessor lists")
            output = audit(data)
    except (ValueError, OSError) as error:
        parser.error(str(error))
    print(json.dumps(output))


if __name__ == "__main__":
    main()

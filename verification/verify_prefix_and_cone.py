"""Exact rational and algebraic certificates for three-head slacks, exterior-chain prefixes, and the 3-semiorder tail."""

from fractions import Fraction
from itertools import permutations

def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def head_classes():
    orders = list(permutations((1, 2, 3)))
    classes = [(1, [perm]) for perm in orders]
    for i, j, k in orders:
        if i < j:
            classes.append((2, [(i, j, k), (j, i, k)]))
    classes.append((3, orders))
    slacks = []
    for length, words in classes:
        slack = 0
        for word in words:
            pos = word.index
            w = 3 * max(0, length - pos(1)) - (length + 2)

            def inversion(i, j):
                return (length + 2) * (3 * int(pos(j) < pos(i)) - 1)

            slack += (101 + 18*w + 10*inversion(1, 2) + 2*inversion(1, 3)
                      + 4*inversion(2, 3) - 53*length)
        slacks.append(Fraction(slack, len(words)))
    require(slacks == [0, 36, 36, 54, 0, 90, 0, 0, 27, 0], 'three-head slacks mismatch')
    return slacks


def chain_prefixes():
    scale, root = 10**6, 292500
    ends = [root, 293000, 294000, 296000, 300000, 307000, 318000,
            335000, 360000, 395000, 440000, 490000, 500000]

    def ceiling(z, d):
        return ((scale + z) * scale**2 + 3*d - 1) // (3*d)

    rows = []
    for left, right in zip(ends, ends[1:]):
        target = scale - root
        upper = [target]*3
        for iteration in range(1, 26):
            lower = [max(0, target - sum(upper) + x) for x in upper]
            following = upper[:]
            for j in range(3):
                i, k = [v for v in range(3) if v != j]
                d = scale**2 + scale*(lower[i] + lower[k]) + 2*lower[i]*lower[k]
                following[j] = min(following[j], ceiling(right, d))
                for i in range(j):
                    k = 3-i-j
                    d = scale*(scale + 3*left-root) + (scale+6*left-3*root)*lower[k]
                    following[j] = min(following[j], ceiling(left, d))
            upper = following
            if sum(upper) < target:
                rows.append((right, iteration, sum(upper)))
                break
        else:
            raise ArithmeticError("prefix box did not close")
    return rows


# Arithmetic in Q[t]/(t^4 + 3t^3 + t^2 + t - 1).
def field(coeff):
    coeff = list(coeff)
    while len(coeff) > 4:
        value = coeff.pop()
        for i, factor in enumerate((1, -1, -1, -3), len(coeff)-4):
            coeff[i] += value*factor
    return tuple(coeff + [0]*(4-len(coeff)))


def lin(terms):
    terms = tuple(terms)
    return tuple(sum(a*p[i] for a, p in terms) for i in range(4))


def bounds(p, lo, hi):
    return (sum(a*(lo if a >= 0 else hi)**i for i, a in enumerate(p)),
            sum(a*(hi if a >= 0 else lo)**i for i, a in enumerate(p)))


def tail():
    one, zero = field([1]), field([])
    b, c, d = field([0, 1, 1]), field([0, 0, 2, 1]), field([0, 1])
    r = (one, b, c, d)
    transfer = ((1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (1, 0, 0, 0))
    prev = (field([0, 0, 1, 2]), zero, c, zero)
    curr = (field([0, 0, 0, 3, 3]), field([0, 0, 0, 1, 2]), zero,
            field([0, 0, 0, 1, 2]))
    slack_prev = [lin([(1, x), (-3, y)]) for x, y in zip(r, prev)]
    slack_curr = [lin([(1, x), (-3, y)]) for x, y in zip(r, curr)]
    slack_next = [lin(zip(row, slack_curr)) for row in transfer]
    v = [lin(zip((56, 74, 105), col)) for col in zip(slack_prev, slack_curr, slack_next)]
    cap = [v[0], v[3], lin([(1, v[1]), (1, v[2])]), lin([(1, v[1]), (1, v[3])])]
    lo = Fraction(4580046149505443, 10**16)
    hi = lo + Fraction(1, 10**16)
    quartic = lambda t: t**4 + 3*t**3 + t**2 + t - 1
    require(quartic(lo) < 0 < quartic(hi), 'quartic root bracket failed')
    for p, bound in zip(cap, [8083, -8698, -8680, -21]):
        require(1000*bounds(p, lo, hi)[1] < bound, 'tail coefficient bound failed')
    require(15*8083 < 14*8680, '14/15 threshold check failed')
    require(all(bounds(lin([(1, x), (-2, y)]), lo, hi)[0] > 0 for x, y in zip(r, curr)), 'half-balance sign failed')
    return cap


if __name__ == "__main__":
    print("Three-head slacks", [int(v) for v in head_classes()])
    print("Exterior-prefix boxes", chain_prefixes())
    print("Tail coefficient polynomials", tail())

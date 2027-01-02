"""Exact local counts and endpoint arithmetic for the diamond-lattice bound.

The five-lane strip estimate is the input from #388870. The proof of the
slice comparison accompanies this calculation. No transfer matrix is
recomputed here. Only Python 3.12 standard-library modules are required.
"""

from fractions import Fraction
from itertools import combinations, product
import json


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def local_counts():
    # Pair port 0 with each other port. The remaining pair is then forced.
    ports = range(4)
    pairings = []
    for partner in (1, 2, 3):
        other = tuple(i for i in ports if i not in (0, partner))
        pairings.append(((0, partner), other))

    multiplicities = set()
    for incoming in combinations(ports, 2):
        compatible = [
            pairs for pairs in pairings
            if all((i in incoming) != (j in incoming) for i, j in pairs)
        ]
        multiplicities.add(len(compatible))
        # Ports 0 and 1 are the two edges of the marked cycle.
        possible = sum((0, 1) in pairs for pairs in compatible)
        check(possible == int((0 in incoming) != (1 in incoming)),
              "incorrect marked-pair multiplicity")
    check(len(pairings) == 3 and multiplicities == {2},
          "incorrect local pairing count")
    return len(pairings), multiplicities.pop()


def slice_counts(length):
    # Bit i directs the edge from i to i+1 when set, backwards otherwise.
    directed = 0
    other = 0
    for word in product((0, 1), repeat=length):
        arrivals = [word[i - 1] + 1 - word[i] for i in range(length)]
        check(sum(arrivals) == length, "incorrect cycle incidences")
        if all(count == 1 for count in arrivals):
            directed += 1
        else:
            check(0 in arrivals and 2 in arrivals, "missing forced imbalance")
            other += 1
    check((directed, other) == (2, 1022), "incorrect cycle count")
    # In units of 2^(c-1) completions for c exterior components, each
    # directed word has weight 2. Each other word has weight at most 1.
    p = Fraction(2 * directed, 2 * directed + other)
    check(p == Fraction(4, 1026), "incorrect directed probability bound")
    return p


def check_upper(strip_bound, claimed, factor, sites):
    # w^sites <= factor * strip_bound^sites. Compare rationals directly.
    check(0 < factor < 1 and 0 < claimed < strip_bound,
          "invalid upper-bound parameters")
    check(factor * strip_bound ** sites < claimed ** sites,
          "insufficient upper-bound margin")


def main():
    choices, multiplicity = local_counts()
    # On N vertices every one of choices^N pairings gives circuits that
    # can be oriented. Each Eulerian orientation occurs multiplicity^N times.
    lower = Fraction(choices, multiplicity)
    check(lower == Fraction(3, 2), "incorrect lower endpoint")

    length = 10
    p = slice_counts(length)
    # The pairing obstruction costs at least 2^(-length) when the two
    # directed cycles are opposite. The reversal average supplies 1/2.
    epsilon = Fraction(1, 2 * multiplicity ** length)
    check(epsilon == Fraction(1, 2048), "incorrect reversal factor")
    factor = 1 - epsilon * p ** 2
    sites = 2 * length

    # The reported interval uses only the merged five-lane input #388870.
    upper = "1.50983999945"
    check_upper(Fraction("1.50984"), Fraction(upper), factor, sites)

    # Conditional arithmetic only. This neither verifies the proposed
    # strip input in #423630 nor uses its endpoint in the reported claim.
    check_upper(Fraction("1.50983758"), Fraction("1.50983757944"),
                factor, sites)
    print(json.dumps({"interval": [str(lower), upper]}, separators=(",", ":")))


if __name__ == "__main__":
    main()

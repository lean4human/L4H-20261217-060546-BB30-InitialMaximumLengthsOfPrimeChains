from functools import cache
from math import isqrt
from time import monotonic

start = monotonic()
entrances = ((5998799, 6002273), (5998891, 6002383),
             (5998891, 6002387), (5998891, 6002389))


@cache
def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


@cache
def longest(bound, first, second):
    if monotonic() - start >= 10:
        raise TimeoutError("replay deadline reached")
    lower = max(second + 1, 2 * second - first - bound)
    upper = 2 * second - first + bound
    tails = ((n,) + longest(bound, second, n)
             for n in range(lower, upper + 1) if prime(n))
    return max(tails, key=len, default=())


reason = "completed"
try:
    for p, q in entrances:
        tails = [longest(bound, p, q) for bound in (8, 9)]
        assert tails[0] == tails[1]
        for a, b, c in zip((p, q) + tails[0], (q,) + tails[0], tails[0]):
            assert b < c and prime(c) and abs(a - 2 * b + c) <= 8
        print(p, q, len(tails[0]), *tails[0])
except TimeoutError as error:
    reason = str(error)
    raise
finally:
    print("completed states:", longest.cache_info().currsize)
    print("reason:", reason, "elapsed seconds:", f"{monotonic() - start:.3f}")

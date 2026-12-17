import os
from itertools import compress
from math import cbrt, gcd, isqrt, prod

# Sieve the primes up to 10000 once, and keep their product (the primorial).
# One gcd against that product then reveals every prime factor up to 10000
# of a number, in C, instead of trial-dividing by each prime in Python.
_LIMIT = 10000
_sieve = bytearray(b"\x01" * (_LIMIT + 1))
_sieve[0:2] = b"\x00\x00"
for _i in range(2, isqrt(_LIMIT) + 1):
    if _sieve[_i]:
        _sieve[_i * _i :: _i] = b"\x00" * ((_LIMIT - _i * _i) // _i + 1)
_PRIMES = list(compress(range(_LIMIT + 1), _sieve))
_PRIMORIAL = prod(_PRIMES)
_SMALL = [p for p in _PRIMES if p < 1000]

# Deterministic Miller-Rabin bases. The first three tiers are the smallest
# strong pseudoprimes to their base sets, so those bases decide every
# number below them; the last set is known to decide every number < 2^64.
_BASES_64 = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def _is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n < 25326001:
        bases = (2, 3, 5)
    elif n < 3215031751:
        bases = (2, 3, 5, 7)
    elif n < 2152302898747:
        bases = (2, 3, 5, 7, 11)
    else:
        bases = _BASES_64
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    for a in bases:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _rho(n):
    """A nontrivial factor of composite n, by Pollard's rho (Brent)."""
    if n % 2 == 0:
        return 2
    c = 1
    while True:
        y = 2
        r = 1
        q = 1
        g = 1
        ys = y
        x = y
        # Brent's cycle search, one gcd per batch of 128 steps. The cap on r
        # abandons a polynomial whose cycle closes without a factor (the
        # x^2 + 1 from 2 trap) and retries with the next constant.
        while g == 1 and r <= 1 << 20:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                step = r - k
                if step > 128:
                    step = 128
                for _ in range(step):
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                g = gcd(q, n)
                k += 128
            r <<= 1
        if g == n:
            # The batch product caught both factors; replay it step by step
            # to isolate one. A single step giving n means this polynomial
            # cycles modulo n itself, so fall through to the next constant.
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(x - ys, n)
            if g != n:
                return g
        elif g != 1:
            return g
        c += 1


def _factor_into(n, mult, counts):
    """Add the prime factorisation of n to counts, exponents scaled by mult."""
    stack = [(n, mult)]
    while stack:
        x, m = stack.pop()
        if x == 1:
            continue
        # Squares first: the root is far cheaper to factor than x itself,
        # and a squared prime would otherwise be rho's hardest case.
        root = isqrt(x)
        if root * root == x:
            stack.append((root, m * 2))
            continue
        if _is_prime(x):
            counts[x] = counts.get(x, 0) + m
            continue
        # Cubes next, for the same reason; the float root is only a guess
        # and the adjustment loops make the test exact.
        root = round(cbrt(x))
        while (root + 1) ** 3 <= x:
            root += 1
        while root ** 3 > x:
            root -= 1
        if root > 1 and root * root * root == x:
            stack.append((root, m * 3))
            continue
        d = _rho(x)
        stack.append((d, m))
        stack.append((x // d, m))


def _sigma(n):
    """Sum of all positive divisors of n, from its prime factorisation."""
    if n <= 1:
        # 0 has no finite divisor sum and would hang the peel loops below
        # (0 % p == 0 forever); 1's only divisor is itself. Negatives take
        # the divisor sum of their absolute value.
        if n == 0:
            return 0
        if n == 1:
            return 1
        n = -n
    result = 1
    m = n
    g = gcd(_PRIMORIAL, m)
    if g > 1:
        # g is the product of the distinct primes up to 10000 dividing m.
        # Peel off the ones below 1000 by scanning; whatever is left is a
        # prime, or a product of primes between 1000 and 10000, which the
        # general factoriser splits faster than a longer scan would.
        for p in _SMALL:
            if p * p > g:
                break
            if g % p == 0:
                e = 0
                while m % p == 0:
                    m //= p
                    e += 1
                result *= p + 1 if e == 1 else (p ** (e + 1) - 1) // (p - 1)
                while g % p == 0:
                    g //= p
                if g == 1:
                    break
        if g > 1:
            counts = {}
            _factor_into(g, 1, counts)
            for p in counts:
                e = 0
                while m % p == 0:
                    m //= p
                    e += 1
                result *= p + 1 if e == 1 else (p ** (e + 1) - 1) // (p - 1)
    if m > 1:
        counts = {}
        _factor_into(m, 1, counts)
        for p, e in counts.items():
            result *= p + 1 if e == 1 else (p ** (e + 1) - 1) // (p - 1)
    return result


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    names = sorted(os.listdir(in_dir))
    name = next((name for name in names if name.endswith(".in")), names[0])
    with open(os.path.join(in_dir, name), "rb") as handle:
        nums = list(map(int, handle.read().split()))
    xs = nums[1 : 1 + nums[0]] if nums else []
    cache = {}
    lines = []
    for x in xs:
        value = cache.get(x)
        if value is None:
            value = _sigma(x)
            cache[x] = value
        lines.append(str(value))
    os.makedirs(out_dir, exist_ok=True)
    out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
    with open(os.path.join(out_dir, out_name), "w") as handle:
        handle.write("\n".join(lines) + ("\n" if lines else ""))


main()

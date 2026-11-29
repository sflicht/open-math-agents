"""Reproduce the finite prime and successor-factor searches. Requires SymPy."""
from sympy import isprime, primerange

SMALL_PRIMES = list(primerange(3, 1500))
EXCLUDED_IN_PRIOR_REDUCTION = {10, 11, 13, 15, 16, 17, 20, 35, 36, 40}


def scan(low, high, multiplier_limit):
    for u in range(low, high + 1):
        for j in range(1, multiplier_limit, 2):
            p = j * 2**u + 1
            if any(p != q and p % q == 0 for q in SMALL_PRIMES):
                continue
            if not isprime(p) or pow(29, 2**u, p) != 1:
                continue
            for t in range(u - 1, 9, -1):
                residue = pow(29, 2**t, p)
                if residue == 1:
                    continue
                if residue == p - 1 and t not in EXCLUDED_IN_PRIOR_REDUCTION:
                    if p % 3 == 2:
                        print(t, p, 'direct divisor')
                    else:
                        witness = next((q for q in SMALL_PRIMES
                                        if q % 3 == 2 and q not in (17, 29)
                                        and (p + 1) % q == 0), None)
                        if witness is not None:
                            print(t, p, 'successor factor', witness)
                break


if __name__ == '__main__':
    scan(11, 140, 750)
    scan(141, 400, 180)
    scan(401, 1000, 60)

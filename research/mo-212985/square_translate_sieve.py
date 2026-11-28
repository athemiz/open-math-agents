"""Binary linear equations required by a simultaneous rational translate of four squares."""
from functools import cache
from itertools import combinations, product


@cache
def prime_factors(n):
    result = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            result.append(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        result.append(n)
    return set(result)


@cache
def squareclass(n, prime):
    valuation = 0
    while n % prime == 0:
        valuation += 1
        n //= prime
    return 2 * (valuation % 2) + int(pow(n % prime, (prime - 1) // 2, prime) != 1)


def local_images(a, b, prime):
    # Two bits encode valuation parity and the quadratic character of the unit.
    # For negative valuation all three local classes agree and their product is 1.
    allowed = {(0, 0, 0)}
    roots = (0, -a, -b)

    def add(values):
        if values[0] ^ values[1] ^ values[2] == 0:
            allowed.add(tuple(values))

    def visit(center, scale, depth, indices, known):
        if len(indices) == 1:
            i = indices[0]
            values = known.copy()
            values[i] = values[(i + 1) % 3] ^ values[(i + 2) % 3]
            add(values)
            return
        groups = {}
        for i in indices:
            r = (roots[i] - center) // scale % prime
            groups.setdefault(r, []).append(i)
        for digit, remaining in groups.items():
            values = known.copy()
            for r, members in groups.items():
                if r != digit:
                    for i in members:
                        values[i] = 2 * (depth % 2) + squareclass(digit - r, prime)
            visit(center + scale * digit, scale * prime, depth + 1, remaining, values)
        if prime <= 100:
            signs = {tuple(squareclass(digit - r, prime) for r in groups)
                     for digit in range(prime) if digit not in groups}
        else:
            # Allow extra signs: retaining excess local classes keeps every true solution.
            signs = product((0, 1), repeat=len(groups))
        for pattern in signs:
            values = known.copy()
            for members, sign in zip(groups.values(), pattern):
                for i in members:
                    values[i] = 2 * (depth % 2) + sign
            add(values)

    visit(0, 1, 0, [0, 1, 2], [None, None, None])
    return allowed



class Equations:
    def __init__(self):
        self.rows = []
        self.basis = {}
        self.contradiction = None

    def add(self, form, bit, origin):
        index = len(self.rows)
        self.rows.append((form, bit, origin))
        if self.contradiction is not None:
            return
        used = 1 << index
        while form:
            pivot = form.bit_length() - 1
            if pivot not in self.basis:
                self.basis[pivot] = form, bit, used
                return
            a, b, c = self.basis[pivot]
            form, bit, used = form ^ a, bit ^ b, used ^ c
        if bit:
            self.contradiction = [i for i in range(index + 1) if (used >> i) & 1]
            a = b = 0
            for i in self.contradiction:
                x, y, _ = self.rows[i]
                a, b = a ^ x, b ^ y
            assert (a, b) == (0, 1)


def binary_character(n):
    return int(n % 4 == 3) | (int(n % 8 in (3, 5)) << 1)


def obstruction(offsets, anchor=None, fixed_centers=False):
    if list(offsets) != sorted(set(offsets)) or any(x % 8 for x in offsets):
        raise ValueError("Supply four distinct increasing multiples of eight")
    if len(offsets) != 4:
        raise ValueError("Four offsets are required")
    system = Equations()
    variables = []
    groups = {}
    for i, j in combinations(range(4), 2):
        factors = sorted(prime_factors((offsets[j] - offsets[i]) // 4) - {2})
        choices = [-1] + factors
        groups[i, j] = []
        for factor in choices:
            groups[i, j].append((1 << len(variables), factor))
            variables.append((i, j, factor))

    def sign(edge):
        return groups[edge][0][0]

    for j in (2, 3):
        for i in range(1, j):
            system.add(sign((0, j)) ^ sign((i, j)), 0, ("real", i, j))

    @cache
    def coords(edge, prime):
        forms = [0, 0]
        for mask, factor in groups[edge]:
            code = binary_character(factor) if prime == 2 else squareclass(factor, prime)
            for k in (0, 1):
                if code & (1 << k):
                    forms[k] ^= mask
        return forms

    for i, j, k in combinations(range(4), 3):
        a, b = (offsets[j] - offsets[i]) // 4, (offsets[k] - offsets[i]) // 4
        local_primes = sorted((prime_factors(a) | prime_factors(b) | prime_factors(b-a)) - {2})
        d0 = (1 + a*b) * pow(1-a-b, -1, 8) % 8
        for prime in [2] + local_primes:
            uv, uw, vw = coords((i, j), prime), coords((i, k), prime), coords((j, k), prime)
            forms = [uv[0]^uw[0], uv[1]^uw[1], uv[0]^vw[0], uv[1]^vw[1]]
            if prime == 2:
                target = binary_character(d0) | (binary_character(d0 + a) << 2)
                for s in range(4):
                    system.add(forms[s], (target >> s) & 1, (i,j,k,prime,1 << s))
            else:
                images = {d | (e << 2) for d,e,_ in local_images(a,b,prime)}
                for test in range(1, 16):
                    if any((test & x).bit_count() % 2 for x in images):
                        continue
                    form = 0
                    for s in range(4):
                        if (test >> s) & 1:
                            form ^= forms[s]
                    system.add(form, 0, (i,j,k,prime,test))
    if anchor is not None:
        edge, value = anchor
        if value == 0:
            raise ValueError("The anchor must be nonzero")
        remaining = abs(value)
        for mask, factor in groups[edge]:
            bit = int(value < 0) if factor == -1 else 0
            if factor > 0:
                while remaining % factor == 0:
                    remaining //= factor
                    bit ^= 1
            system.add(mask, bit, ("anchor", *edge, factor))
        if remaining != 1:
            raise ValueError("The anchor has a prime outside its edge support")
        if fixed_centers:
            if offsets[0] != 0 or edge[0] != 0 or value >= 0 or offsets[edge[1]] != 4*value*(value-1):
                raise ValueError("The fixed centers require offsets 0 and 4p(p+1), anchor -p")
            p = -value
            centers = {0: 1, edge[1]: 2*p+1}
            for (i,j), group in groups.items():
                expected = 1 - (offsets[i]+offsets[j])//4
                for k, form in enumerate(coords((i,j),2)):
                    system.add(form, (binary_character(expected)>>k)&1, ("unit",i,j,k))
                for mask, factor in group[1:]:
                    if not any(vertex in centers and centers[vertex] % factor for vertex in (i,j)):
                        continue
                    n, odd = (offsets[j]-offsets[i])//4, False
                    while n%factor==0:
                        n//=factor
                        odd=not odd
                    if not odd:
                        system.add(mask,0,("coprime",i,j,factor))
    elif fixed_centers:
        raise ValueError("The fixed centers require an anchor")
    return variables, system

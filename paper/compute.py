"""Recompute the finite reductions using sets of occupied cells."""

from functools import lru_cache
from itertools import product

from ouropen_emit import Emitter


@lru_cache(None)
def pairs(n):
    # Generate all disjoint unions of placements across two columns.
    masks = {(0, 0)}
    for j in range(n - 1):
        for x, y in ((3, 1), (3, 2), (1, 3), (2, 3)):
            a, b = x << j, y << j
            masks |= {(u | a, v | b) for u, v in masks
                      if not (u & a or v & b)}
    return masks


@lru_cache(None)
def step(n, col, suffix):
    return frozenset(a for a, b in pairs(n)
                     if b & col == b and col ^ b in suffix)


def states(c, small=False):
    empty = (0, 0, frozenset([0]), False, False, False, frozenset())
    seen = {empty}
    todo = [empty]
    while todo:
        t, r, m, one, two, odd, _ = todo.pop()
        for h in range(max(1, t), c + 1):
            if t == h == 1:
                continue
            masks = step(c + 1, (1 << h) - 1, m)
            alt = step(c + 1, (1 << (c - 1)) - 1, m) if h == c else frozenset()
            flags = (one or h == 1, two or h == 2, odd ^ (h == 3), alt)
            row = (h, (r + h) % 3, masks, *(flags if small else empty[3:]))
            if row not in seen:
                seen.add(row)
                todo.append(row)
    return seen


def bad(c, a, b):
    def directed(x, y):
        t, r, _, one, two, odd, _ = x
        if c == 2:
            return t == 1
        if c == 3:
            return ((not y[0] and not odd) or
                    (not r and not odd and not y[1] and not y[5]) or
                    (one and not two and odd and y[0] <= 2 and y[1] == 2))
        return t <= 3 and one and not two and not odd

    if c == 4:
        return directed(a, b) and directed(b, a)
    return directed(a, b) or directed(b, a)


@lru_cache(None)
def fits(n, cols, m):
    for col in reversed(cols[1:]):
        m = step(n, col, m)
    return cols[0] in m


def small_cases(c):
    words = states(c, True)
    count = 0
    for a, b in product(words, repeat=2):
        if (c*c + a[1] + b[1]) % 3:
            continue
        count += 1
        def possible(q):
            cols = tuple((1 << (c - (q >> j & 1))) - 1 for j in range(c))
            return fits(c + 1, cols, a[6] if q >> c else a[2])
        if any(map(possible, b[2])) == bad(c, a, b):
            raise ValueError((c, a, b))
    return count


NOTCHES = (0, 4, 3, 6)


def bridge(a, m, q, r, strip=False):
    for u in NOTCHES:
        if u.bit_count() != r:
            continue
        cols = tuple(((1 << a) - 1) ^ (u >> j & 1) ^
                     ((q >> j & 1) << (a if strip else a - 1))
                     for j in range(5))
        if fits(a + 1, cols, m):
            return True
    return False


def main():
    out = Emitter()
    count = sum(map(small_cases, (2, 3, 4)))
    out.emit('pairs', count, note='Ordered small states with valid area')
    legs = states(4)
    for a in range(5, 9):
        for arm, leg in product(states(a), legs):
            r = (5*a + arm[1] + leg[1]) % 3
            if not any(bridge(a, arm[2], q, r) for q in leg[2]):
                raise ValueError((a, arm, leg))
    todo = [(r, m) for _, r, m, *_ in states(5)]
    seen = set()
    while todo:
        r, m = todo.pop()
        if (r, m) in seen:
            continue
        seen.add((r, m))
        for q in NOTCHES:
            if not bridge(4, m, q, (20 + r + q.bit_count()) % 3, True):
                raise ValueError((r, m, q))
        todo.append(((r + 4) % 3, step(5, 15, m)))
    out.check('strip', bool(seen))
    out.save()


if __name__ == '__main__':
    main()

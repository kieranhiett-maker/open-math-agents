"""Polynomial-delay simultaneous conjugacy representatives. Python 3."""
from itertools import combinations


def canonical(n, perms):
    """Canonical table of the union of rooted, edge-coloured components."""
    pending = set(range(n))
    parts = []
    while pending:
        def rooted(root):
            order = [root]
            label = {root: 0}
            for x in order:
                for p in perms:
                    y = p[x]
                    if y not in label:
                        label[y] = len(order)
                        order.append(y)
            table = tuple(tuple(label[p[x]] for x in order) for p in perms)
            return order, table
        vertices, _ = rooted(min(pending))
        pending.difference_update(vertices)
        parts.append((len(vertices), min(rooted(v)[1] for v in vertices)))
    rows = [[] for _ in perms]
    offset = 0
    for size, table in sorted(parts):
        for row, entries in zip(rows, table):
            row.extend(offset + y for y in entries)
        offset += size
    return tuple(map(tuple, rows))


def neighbours(n, perms):
    seen = set()
    for i, p in enumerate(perms):
        for a, b in combinations(range(n), 2):
            q = list(p)
            q[a], q[b] = q[b], q[a]
            seen.add(canonical(n, perms[:i] + (tuple(q),) + perms[i+1:]))
    return sorted(seen)


def rank(perms):
    return sum(x != y for p in perms for x, y in enumerate(p))


def representatives(n, d):
    root = (tuple(range(n)),) * d
    yield root
    def children(s):
        h = rank(s)
        for t in neighbours(n, s):
            if rank(t) > h and next(
                u for u in neighbours(n, t) if rank(u) < rank(t)
            ) == s:
                yield t
    stack = [children(root)]
    while stack:
        try:
            child = next(stack[-1])
        except StopIteration:
            stack.pop()
            continue
        yield child
        stack.append(children(child))

"""Independent finite counting checks, without importing the graph generator."""
from itertools import combinations, product
from math import factorial
import json


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def preprocess(n, edges):
    V = sorted({x for pair in edges for x in pair})
    if not V:
        return (0, 1), {(0, 1), (1, 0)}
    return V, set(edges) | {(b, a) for a, b in edges}


def scan_cells(q, X, R):
    # Fill from northwest to southeast using ONLY tile legality and already
    # present immediate left/up labels. Do not enforce injectivity or cliques.
    cells = []
    result = set()

    def recurse():
        i, j = divmod(len(cells), q)
        if i == q:
            result.add(tuple(cells))
            return
        xx = X if j == 0 else (cells[-1][0],)
        yy = X if i == 0 else (cells[-q][1],)
        for x, y in product(xx, yy):
            if ((x == y) if i == j else ((x, y) in R)):
                cells.append((x, y))
                recurse()
                cells.pop()

    recurse()
    return result


def all_graphs():
    totals = dict(input_graphs=0, reductions=0, empty_remainders=0,
                  ordered_solutions=0, clique_subsets=0)
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = {e for i, e in enumerate(pairs) if mask & (1 << i)}
            X, R = preprocess(n, edges)
            totals["input_graphs"] += 1
            totals["empty_remainders"] += int(not edges)
            for q in (3, 4, 5):
                cliques = {a for a in combinations(range(n), q)
                           if all(e in edges for e in combinations(a, 2))}
                solutions = scan_cells(q, X, R)
                orders = set()
                for cells in solutions:
                    diagonal = tuple(cells[i*(q+1)][0] for i in range(q))
                    require(tuple(sorted(diagonal)) in cliques, "not a clique")
                    require(cells == tuple(product(diagonal, repeat=2)), "tile mismatch")
                    orders.add(diagonal)
                require(len(orders) == len(solutions) == factorial(q) * len(cliques),
                        "ordered placement count")
                totals["reductions"] += 1
                totals["ordered_solutions"] += len(solutions)
                totals["clique_subsets"] += len(cliques)
    return totals


def pressure(q, n, edges, one_per_cell):
    # Enumerate WEAK PROPAGATION only, not prescribed cell consistency.
    # Every first or receiving wire other than a last wire must send.
    labels = {}
    def bit(axis, line, step, token):
        if step == q:
            return 0
        key = (axis, line, step, token if step else None)
        return 1 << labels.setdefault(key, len(labels))

    initial = sum(bit(b, i, 0, None) for b, i in product("rc", range(q)))
    tiles, cells = [], []
    for i, j in product(range(q), repeat=2):
        cell = []
        for x, y in product(range(n), repeat=2):
            if not (x == y if i == j else tuple(sorted((x, y))) in edges):
                continue
            send = bit("r", i, j, x) | bit("c", j, i, y)
            recv = bit("r", i, j + 1, x) | bit("c", j, i + 1, y)
            cell.append(len(tiles))
            tiles.append((send, recv, (i, j, x, y)))
        cells.append(cell)
    if one_per_cell:
        choices = product(*cells)
    else:
        choices = (choice for d in range(q*q + 1)
                   for choice in combinations(range(len(tiles)), d))
    tests, positive = 0, set()
    for selection in choices:
        tests += 1
        sent, need = 0, initial
        for h in selection:
            sent |= tiles[h][0]
            need |= tiles[h][1]
        if not need & ~sent:
            positive.add(frozenset(tiles[h][2] for h in selection))
    X, R = preprocess(n, edges)
    expected = {frozenset((i, j, *s[q*i + j]) for i, j in product(range(q), repeat=2))
                for s in scan_cells(q, X, R)}
    require(positive == expected, "spurious weak propagation pattern")
    return dict(q=q, n=n, edges=len(edges), tests=tests, positive=len(positive),
                scope="one per cell" if one_per_cell else "every hub subset within budget")


def main():
    edge = {(0, 1)}
    path = {(0, 1), (1, 2)}
    triangle = path | {(0, 2)}
    cases = [pressure(2, 2, edge, False), pressure(2, 3, path, False),
             pressure(2, 3, triangle, False), pressure(3, 2, edge, False),
             pressure(3, 3, path, True), pressure(3, 3, triangle, True)]
    print(json.dumps({"exhaustive": all_graphs(), "pressure": cases,
                      "total_pressure_tests": sum(c["tests"] for c in cases)},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

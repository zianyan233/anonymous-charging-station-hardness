"""Build the actual undirected graph; solve by unrestricted reachability and matching."""
from collections import Counter, deque
from itertools import combinations, permutations, product
from random import Random
import json


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def table(n, edges, q):
    """Return the layer diagram with both ends of every channel explicit."""
    require(q > 0 and n > 0, "empty test")
    e = set(edges) | {(b, a) for a, b in edges}
    require(not any(a == b for a, b in e), "loops")
    require(all(any((x, y) in e for y in range(n)) for x in range(n)), "isolates")
    ids, level = {}, []
    first, last = set(), set()
    for axis, a, p in product(range(2), range(q), range(q + 1)):
        for label in [None] if p in (0, q) else range(n):
            w = len(level)
            ids[axis, a, p, label] = w
            level.append(a + p)
            if p == 0:
                first.add(w)
            if p == q:
                last.add(w)

    def line(axis, a, p, label):
        return ids[axis, a, p, None if p in (0, q) else label]

    channels = {}
    for i, j in product(range(q), repeat=2):
        for x, y in product(range(n), repeat=2):
            if ((x == y) if i == j else ((x, y) in e)):
                channels[i, j, x, y] = (
                    (line(0, i, j, x), line(0, i, j + 1, x)),
                    (line(1, j, i, y), line(1, j, i + 1, y)))
    require(len(level) == 2 * q * (2 + (q - 1) * n), "wire count")
    return level, first, last, channels, q * q


def spine(c):
    """Two independent lines, meeting in one hub per stage, no alternative labels."""
    level = list(range(c + 1)) * 2
    channels = {i: ((i, i + 1), (c + 1 + i, c + 2 + i)) for i in range(c)}
    return level, {0, c + 1}, {c, 2 * c + 1}, channels, c


class Physical:
    def __init__(self, diagram, order="standard"):
        level, first, last, channels, c = diagram
        W, h = len(level), len(channels)
        m = 2 * h
        L = 2 * m + c + 3
        k = W * L + len(first)
        require(len(first) == len(last), "unequal side sizes")
        V = 2 * k + h
        adj = [[] for _ in range(V)]
        where = [None] * V
        start, target = {}, {}
        for w, ell in enumerate(level):
            for i in range(L + 1):
                if i > 0 or w in last:
                    t = k + len(target)
                    target[w, i] = t
                    where[t] = ell
                if i < L or w in first:
                    s = len(start)
                    start[w, i] = s
                    where[s] = ell

        def edge(a, b):
            require(a != b and b not in adj[a], "non-simple")
            adj[a].append(b)
            adj[b].append(a)

        for (w, i), s in start.items():
            for j in (i, i + 1):
                if (w, j) in target:
                    edge(s, target[w, j])
        hubs = {a: 2 * k + i for i, a in enumerate(channels)}
        ports = [(a, w, v) for a, pair in channels.items() for w, v in pair]
        if order == "reverse":
            ports.reverse()
        elif order == "scrambled":
            Random(13).shuffle(ports)
        else:
            require(order == "standard", "bad port order")
        for z, (a, w, v) in enumerate(ports):
            require(level[v] == level[w] + 1, "channel levels")
            edge(hubs[a], start[w, z])
            edge(hubs[a], target[v, m + c + 2 + z])

        # Recompute graph properties without using the intended coloring.
        color = {0: 0}
        visit = deque([0])
        while visit:
            a = visit.popleft()
            for b in adj[a]:
                if b not in color:
                    color[b] = 1 - color[a]
                    visit.append(b)
                require(color[a] != color[b], "not bipartite")
        require(len(color) == V, "disconnected")
        require(max(map(len, adj)) == 4, "degree")
        require(all(len(adj[z]) <= 3 for z in range(2 * k)), "path degree")
        require(sum(map(len, adj)) == 2 * (2 * k - W + 4 * h), "edge count")
        require(sum(where[k:2*k]) - sum(where[:k]) == 2 * c, "total displacement")
        self.c, self.k, self.V, self.adj, self.hubs, self.level = c, k, V, adj, hubs, where
        self.direct = [tuple(t - k for t in adj[s] if k <= t < 2*k) for s in range(k)]
        # Warm-start the matching only at a *checked* partial set of direct pairs.
        self.seed_left, self.seed_right = [-1] * k, [-1] * k
        for w in range(W):
            for i in range(L):
                s, t = start[w, i], target[w, i + 1] - k
                require(t in self.direct[s] and self.seed_right[t] == -1 and
                        self.seed_left[s] == -1, "seed is not a direct matching")
                self.seed_left[s], self.seed_right[t] = t, s
        self.loose = [s for s in range(k) if self.seed_left[s] == -1]

    def components(self, C):
        # A non-direct pair is allowed exactly when a component of G[C]
        # is adjacent to both endpoints. No restriction on vertex types in C.
        k, adj = self.k, self.adj
        extra, pending = {}, set(C)
        while pending:
            stack = [pending.pop()]
            left, right = set(), set()
            while stack:
                for u in adj[stack.pop()]:
                    if u in pending:
                        pending.remove(u)
                        stack.append(u)
                    if u < k:
                        left.add(u)
                    elif u < 2 * k:
                        right.add(u - k)
            for s in left:
                extra.setdefault(s, set()).update(right)
        return extra

    def raw(self, s, C):
        # Independent search in the original graph, not in the layer diagram.
        k = self.k
        stack, seen, out = [s], {s}, set()
        while stack:
            for v in self.adj[stack.pop()]:
                if k <= v < 2 * k:
                    out.add(v - k)
                if v in C and v not in seen:
                    seen.add(v)
                    stack.append(v)
        return out

    def feasible(self, C, check_raw=False):
        k = self.k
        require(len(C) <= self.c and all(0 <= a < self.V for a in C), "placement domain")
        extra = self.components(C)
        if check_raw:
            for s in range(k):
                got = set(self.direct[s]) | extra.get(s, set())
                require(got == self.raw(s, C), "reachability algorithms disagree")
        for s, destinations in extra.items():
            for t in destinations:
                require(self.level[t+k] <= self.level[s] + 1, "gain exceeds one")

        left, right = self.seed_left.copy(), self.seed_right.copy()
        for root in self.loose:
            trace, queue = {}, deque([root])
            free = -1
            while free < 0 and queue:
                s = queue.popleft()
                for t in self.direct[s] + tuple(extra.get(s, ())):
                    if t not in trace:
                        trace[t] = s
                        y = right[t]
                        if y < 0:
                            free = t
                            break
                        queue.append(y)
            if free < 0:
                # All neighbors of the reached starts are the matched
                # targets in trace. The free root witnesses Hall deficiency.
                return False
            while free >= 0:
                s = trace[free]
                old = left[s]
                left[s] = free
                right[free] = s
                free = old
        require(len(set(left)) == k and min(left) >= 0, "not bijective")
        for s, t in enumerate(left):
            require(right[t] == s and t in self.raw(s, C), "route reconstruction failed")
        return True


def cliques(n, edges, q, hubs):
    e = set(edges) | {(b, a) for a, b in edges}
    return {frozenset(hubs[i, j, x[i], x[j]] for i, j in product(range(q), repeat=2))
            for x in permutations(range(n), q)
            if all((a, b) in e for a, b in combinations(x, 2))}


def subsets(vs, c):
    for count in range(c + 1):
        yield from combinations(vs, count)


def run():
    records = []

    def exercise(name, graph, candidates, expected, period=113):
        result, hits, checks = Counter(), set(), 0
        for station_list in candidates:
            C = frozenset(station_list)
            full = checks % period == 0
            if full:
                result["dual_reachability"] += 1
            yes = graph.feasible(C, full)
            require(yes == (C in expected), (name, C, "unexpected decision"))
            if yes:
                hits.add(C)
                result["positive"] += 1
            for tag, lo, hi in [("start", 0, graph.k), ("target", graph.k, 2*graph.k),
                                ("hub", 2*graph.k, graph.V)]:
                if any(lo <= a < hi for a in C):
                    result["contains_" + tag] += 1
            checks += 1
        require(hits == expected, name + " omitted a feasible placement")
        records.append(dict(test=name, vertices=graph.V, agents=graph.k, budget=graph.c,
                            checks=checks, unique_positive=len(hits), **result))

    g = Physical(spine(2), "scrambled")
    exercise("two-stage spine: all vertex subsets within budget", g,
             subsets(range(g.V), g.c), {frozenset(g.hubs.values())}, 17)
    edge, path, triangle = [(0, 1)], [(0, 1), (1, 2)], [(0, 1), (0, 2), (1, 2)]
    for q, n, edges, name in [(1, 2, edge, "q1-K2"), (2, 2, edge, "q2-K2"),
                             (2, 3, path, "q2-P3"), (2, 3, triangle, "q2-K3"),
                             (3, 2, edge, "q3-K2"), (3, 3, path, "q3-P3"),
                             (3, 3, triangle, "q3-K3")]:
        for mode in ("standard", "reverse", "scrambled"):
            if mode != "standard" and name not in ("q3-P3", "q3-K3"):
                continue
            g = Physical(table(n, edges, q), mode)
            expected = cliques(n, edges, q, g.hubs)
            if name == "q1-K2":
                exercise(name + ": all vertex subsets within budget", g,
                         subsets(range(g.V), g.c), expected, 1)
            elif name.startswith("q2"):
                exercise(name + ": all hub subsets within budget", g,
                         subsets(g.hubs.values(), g.c), expected)
                if n == 2:
                    mixed = (hs + (s,) for hs in combinations(g.hubs.values(), g.c - 1)
                             for s in range(2 * g.k))
                    exercise(name + ": every three hubs plus one nonhub", g, mixed, set(), 331)
            elif n == 2:
                cells = {}
                for (i, j, _, _), h in g.hubs.items():
                    cells.setdefault((i, j), []).append(h)
                exercise(name + ": all one-per-cell choices", g,
                         product(*cells.values()), expected, 53)
            else:
                rng = Random(200 + len(edges))
                picks = set(expected)
                for found in sorted(map(sorted, expected)):
                    for a in found:
                        picks.add(frozenset(set(found) - {a}))
                        for candidates in (range(g.k), range(g.k, 2*g.k),
                                           sorted(set(g.hubs.values()) - set(found))):
                            picks.add(frozenset(set(found) - {a} | {rng.choice(candidates)}))
                cells = {}
                for (i, j, _, _), h in g.hubs.items():
                    cells.setdefault((i, j), []).append(h)
                for _ in range(40):
                    picks.add(frozenset(rng.choice(v) for v in cells.values()))
                    picks.add(frozenset(rng.sample(range(g.V), g.c)))
                    picks.add(frozenset(rng.sample(list(g.hubs.values()), g.c)))
                exercise(name + " " + mode + ": positives, perturbations and controls", g,
                         sorted(map(sorted, picks)), expected, 43)
    print(json.dumps({"cases": records, "graphs": len(records)-1,
                      "total_checks": sum(row["checks"] for row in records),
                      "dual_reachability_checks": sum(row["dual_reachability"] for row in records)},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    run()

# Anonymous charging station placement is W[1]-hard at range one and degree four

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25136295.svg)](https://doi.org/10.5281/zenodo.25136295)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · December 2026 · Research preprint

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Graph theorem](lean/RExact.lean#L86) · [Audit and assumptions](AUDIT.md) · [Exact replay](verification/replay.txt)

## Answer

[Das, Hanaka, Melissinos and Ono, IJCAI 2026, §7 p. 78](https://www.ijcai.org/proceedings/2026/0009.pdf#page=7) ask whether the number of charging stations, travel range and maximum degree together make placement tractable for anonymous agents. **The problem is W[1]-hard for the joint parameter.** An FPT algorithm would imply FPT = W[1].

Even the following restrictions suffice, simultaneously:

- The undirected graph is connected, simple and bipartite, with maximum degree four.
- Start and target sets are disjoint and have equal size. Their size is not a parameter.
- Range is one. Any vertex may host a station. The assignment is an arbitrary bijection and walks may share stations.

From a graph and a requested clique size q ≥ 3, the reduction uses a budget of q². Feasible station sets are in [bijection with ordered q-cliques](lean/RExact.lean#L59), so the number of feasible sets is q! times the number of q-cliques. Under ETH the restricted problem admits no algorithm in time f(c) N^o(√c), for computable f, station budget c and N physical vertices.

## Why anonymous matching matters

Ordinary agents can move one edge along a long alternating path in either of two locally consistent ways. Changing the way the path is matched sends a choice over an arbitrarily long distance without any agent taking a long trip.

A single cut, selected **after** the station set is known, bounds every walk's progress. The assignment has to achieve the sum of all these upper bounds at the limited number of usable first hops. This first excludes stations at starts, then stations at targets. Every remaining station must serve both of its input contacts and both output contacts. Their individual pairings need not respect channels. Counts, not agent identities, force the choices to agree along every row and column.

## Reproduce

Use Lean 4.33.1, the pinned Mathlib revision and Python 3.11 or later (only the standard library). From a clean checkout:

```sh
sha256sum -c SHA256SUMS
cd lean
lake exe cache get
lake build Recharge
lake env python3 -B ../verification/replay.py
```

The [replay](verification/replay.py) recompiles 14 local modules in an empty temporary directory, with warnings treated as errors. It verifies 61 named axiom reports against the standard whitelist and compares the exact Python outputs byte for byte against their JSON records. See the [Lake axiom transcript](verification/build.log) and [fresh replay](verification/replay.txt).

| Check | Scope |
| :--- | :--- |
| [Physical graph](verification/physical.py) · [output](verification/physical.json) | 91,223 station-set tests by unrestricted reachability and matching. Includes mixed placements, two enumeration-order changes and full physical-vertex sweeps on two small layouts. |
| [Counting](verification/enumeration.py) · [output](verification/enumeration.json) | 3,300 reductions on all 1,100 labelled simple graphs of orders zero through five; 1,531,368 tests of the weaker wire-propagation condition. |

Finite tests are diagnostics. The general combinatorial argument is proved in Lean. The reduction's time bounds, the standard Clique lower bounds and their consequences are explained separately in the paper. This is not a W[1]-membership claim, nor a result about prescribed destinations or total travel limits.

## Citation and license

[CITATION.cff](CITATION.cff) · [MIT license](LICENSE). The paper discloses AI assistance. It is a preprint, not a peer-reviewed publication.

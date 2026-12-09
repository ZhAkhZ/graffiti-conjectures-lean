#!/usr/bin/env python3
"""Lift a periodic pattern in a bicirculant B(m; R, S, T) and report what it gives.

This is a helper for experiments.  It does not search for patterns; it only tells you
what a pattern that you supply does.

A pattern is two lists of the same length k:
    layers[i]  0 (outer, u) or 1 (inner, v): layer of the i-th vertex
    steps[i]   integer: index increment of the edge leaving the i-th vertex
The walk repeats the pattern, each time shifted by D = sum(steps).

Cyclic Haar graphs H(m; S) are the case R = T = empty.

Example (the audited certificate):
    python lift_tool.py
Use from your own script:
    from lift_tool import analyse
    analyse(m, R, S, T, layers, steps)
"""
from math import gcd


def step_is_edge(m, R, S, T, l0, l1, d):
    """Is (l0, x) -- (l1, x + d) an edge of B(m; R, S, T)?  (R, T given as sets mod m.)"""
    d %= m
    if (l0, l1) == (0, 0):
        return d in R and d != 0
    if (l0, l1) == (1, 1):
        return d in T and d != 0
    if (l0, l1) == (0, 1):
        return d in S
    return (-d) % m in S


def analyse(m, R, S, T, layers, steps, verbose=True):
    """Return a dict describing the lift of the pattern; print a summary if verbose."""
    R = {x % m for x in R}
    T = {x % m for x in T}
    S = {x % m for x in S}
    k = len(steps)
    assert k == len(layers) and k > 0
    bad = [i for i in range(k)
           if not step_is_edge(m, R, S, T, layers[i], layers[(i + 1) % k], steps[i])]
    D = sum(steps)
    g = gcd(m, D)
    reps = m // g                       # number of repetitions before the walk closes
    walk = []
    x = 0
    for _ in range(reps):
        for lay, st in zip(layers, steps):
            walk.append((lay, x % m))
            x += st
    distinct = len(set(walk))
    pos = [sum(steps[:i]) for i in range(k)]
    classes = [(layers[i], pos[i] % g) for i in range(k)]
    info = {
        "k": k,
        "invalid_steps": bad,
        "D": D,
        "gcd(m,D)": g,
        "repetitions": reps,
        "walk_length": len(walk),
        "distinct_vertices": distinct,
        "pattern_distinct_mod_g": len(set(classes)) == k,
        "is_cycle": not bad and distinct == len(walk),
        "is_hamilton_cycle": not bad and distinct == len(walk) == 2 * m,
    }
    if verbose:
        print("m = %d, pattern length k = %d" % (m, k))
        print("  steps that are not edges:", bad if bad else "none")
        print("  D = %d, gcd(m, D) = %d, closes after %d repetitions" % (D, g, reps))
        print("  closed walk: %d steps, %d distinct vertices (graph has %d)"
              % (len(walk), distinct, 2 * m))
        print("  pattern vertices distinct mod gcd(m, D):", info["pattern_distinct_mod_g"])
        if info["is_hamilton_cycle"]:
            print("  => Hamilton cycle")
        elif info["is_cycle"]:
            print("  => a cycle of length %d; its translates give %d disjoint cycles"
                  % (len(walk), 2 * m // len(walk)))
        else:
            print("  => not a cycle")
    return info


def lean_lists(layers, steps):
    """The pattern as Lean list literals, ready to paste next to B15015.lean."""
    lay = ", ".join("true" if l else "false" for l in layers)
    st = ", ".join(str(s) for s in steps)
    return "def layers : List Bool :=\n  [%s]\n\ndef steps : List ℤ :=\n  [%s]" % (lay, st)


if __name__ == "__main__":
    LAYERS = (0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1)
    STEPS = (-2310, 455, 1155, -3575, 2310, 2310, 3575, 1155, 1155, 0, 2310, 2310, 455,
             1155, 0, -2310, 3575, -1155, -1155, -1001, -2310, -2310, 3575, -1155, -1155, -455)
    analyse(15015, {2310, -2310}, {0, 455, 3575, 1001}, {1155, -1155}, LAYERS, STEPS)
    print()
    # the two small examples of UNDERSTANDING.md, Section 2
    analyse(9, {1, -1}, {0, 3}, {1, -1}, (0, 0, 0, 1, 1, 1), (1, 1, 3, -1, -1, 0))
    print()
    analyse(9, {1, -1}, {0, 3}, {1, -1}, (0, 0, 0, 1, 1, 1), (1, 1, 0, -1, -1, 0))

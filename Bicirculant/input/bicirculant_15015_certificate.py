"""Hamilton cycle in the B(15015;2310,{0,455,3575,1001},1155) of
Bonvicini, Pisanski and Žitnik, arXiv:2611.05531, section 5.
Run with Python 3. No third-party packages needed. This is a computational
witness; it can be translated to a permutation or cyclic list in Lean.
"""
from math import gcd

M = 15015
# Layer 0 is the outer rim. Layer 1 is the inner rim.
# Entry i gives the layer and index increment of the edge leaving vertex i.
LAYERS = (0,0,1,1,0,0,0,1,1,1,0,0,0,1,1,0,0,1,1,1,0,0,0,1,1,1)
STEPS = (-2310,455,1155,-3575,2310,2310,3575,1155,1155,0,2310,2310,455,
         1155,0,-2310,3575,-1155,-1155,-1001,-2310,-2310,3575,-1155,-1155,-455)
SPOKES = {0, 455, 3575, 1001}

def adjacent(left, right):
    a, x = left
    b, y = right
    if a == b:
        step = 2310 if a == 0 else 1155
        return (y-x) % M in {step, (-step) % M}
    offset = y-x if a == 0 else x-y
    return offset % M in SPOKES

def cycle():
    index = 0
    for _ in range(M // gcd(M, sum(STEPS))):
        for layer, change in zip(LAYERS, STEPS):
            yield layer, index
            index = (index + change) % M

if __name__ == "__main__":
    vertices = list(cycle())
    universe = {(layer, x) for layer in (0, 1) for x in range(M)}
    if len(vertices) != len(universe) or set(vertices) != universe:
        raise ValueError("Vertex coverage failed")
    for left, right in zip(vertices, vertices[1:] + vertices[:1]):
        if not adjacent(left, right):
            raise ValueError(f"Invalid edge from {left} to {right}")
    print(f"Verified {len(vertices)} distinct vertices and all closing-cycle edges.")

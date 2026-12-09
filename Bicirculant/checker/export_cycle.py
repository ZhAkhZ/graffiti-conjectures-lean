#!/usr/bin/env python3
"""Export the vertex list produced by the certificate under audit.

Only the certificate's `cycle()` generator is executed; its `adjacent` function
is never called.  The output is a plain text file, one vertex per line
("u i" for the outer vertex u_i, "v i" for the inner vertex v_i), which
check_bicirculant.py verifies against the graph built from the paper's definition.

Usage:  python -I export_cycle.py <certificate.py> <out.txt>
"""
import sys
import importlib.util

spec = importlib.util.spec_from_file_location("certificate_under_audit", sys.argv[1])
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)            # the __main__ block of the certificate does not run

with open(sys.argv[2], "w") as out:
    count = 0
    for layer, index in mod.cycle():
        out.write("%s %d\n" % ("u" if layer == 0 else "v", index))
        count += 1
print("wrote", count, "vertices to", sys.argv[2])

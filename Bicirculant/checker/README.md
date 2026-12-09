# Checker

Pure Python 3 standard library.

| File | Purpose |
|---|---|
| `check_bicirculant.py` | Builds B(15015; 2310, {0,455,3575,1001}, 1155) from the paper's definition and verifies a Hamilton cycle. Shares no code with the certificate. |
| `export_cycle.py` | Runs only the certificate's `cycle()` generator and writes the 30030 vertices to a text file. |
| `cycle_from_certificate.txt` | That vertex list ("u i" / "v i", one per line). SHA-256 `ffa25f266e2b1fe63e258081ec3b8d6c0374b7c0b49983294df5aec7218103a2`. |
| `check_output.txt` | Output of the run on 2026-12-08. |
| `lift_tool.py` | Helper for experiments: reports what a given pattern lifts to in any B(m; R, S, T). Does not search. |

Run:

```
python -I export_cycle.py ../input/bicirculant_15015_certificate.py cycle_from_certificate.txt
python check_bicirculant.py cycle_from_certificate.txt
python lift_tool.py
```

`check_bicirculant.py` exits with status 0 and prints `ALL CHECKS PASSED` only if every
check passes. It takes under a second.

What is checked: R = −R, T = −T, 0 ∉ R ∪ T, 0 ∈ S; 30030 vertices; 90090 distinct edges;
6-regular; connected; then for each vertex list: length 30030, no repeats, every vertex
present, every consecutive pair (including last to first) is an edge.

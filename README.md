# Futoshiki Blitz solver

Fast exact Futoshiki solver in Python 3.13 (standard library only).

- Bitmask domains per cell.
- Queue-driven propagation: singleton values leave their row and column;
  each inequality pushes the other cell's bound (arc consistency on `<`).
- Static chain bounds from the inequality DAG trim initial domains.
- Hidden singles per row/column with dirty-unit tracking.
- MRV branching (fewest remaining values first), domains copied per branch.

Reads the batch from the single `.in` file in `/input` and writes the
solved grids to the matching `.out` file in `/output`.

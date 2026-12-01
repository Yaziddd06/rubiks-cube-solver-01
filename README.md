# Rubik's Cube Solver — make.fun entry

An original two-phase Rubik's Cube solver written from scratch for the
make.fun `rubiks-cube-solver-01` bounty. It reads ten scrambled 3x3 cubes and
writes a short move sequence for each, fast enough to finish well inside the
60-second limit and deterministic across runs.

## How it works

The solver is a two-phase (Kociemba-style) search, implemented entirely in
this one file with no dependencies and no shipped lookup tables — every table
is built at run time in about a second.

- **Cube model.** The cube is kept as cubie data: corner permutation and
  orientation, edge permutation and orientation. A move is a permutation of
  those arrays, composed from the six basic quarter turns.
- **Phase 1 — reach the subgroup G1.** An IDA* (iterative deepening A*)
  search over Kociemba coordinates (corner twist 2187, edge flip 2048, slice
  495) drives the cube into the subgroup where all corners and edges are
  oriented and the middle-slice edges are in place. It is guided by small
  pruning tables built at run time by breadth-first search: single-coordinate
  tables plus the slice/twist and slice/flip pair tables. Iterative
  deepening means the shallowest phase-1 routes are tried first, so the
  first complete answer is already short.
- **Phase 2 — finish inside G1.** From each phase-1 route, a second IDA*
  over the remaining coordinates (corner permutation, U/D edge permutation,
  slice-edge permutation, with the 10 quarter/half turns that preserve G1)
  finds the shortest finish, guided by the corner/slice and edge/slice pair
  pruning tables. Only a total shorter than the best so far is kept, so the
  answer keeps improving while the fixed node budget remains.
- **Determinism and budget.** Work is limited by a fixed node budget per
  cube (30,000,000 nodes), never by the wall clock, so two runs on the same
  input write byte-identical output. Every candidate answer is replayed on
  the original cube and only recorded if it really solves it.

## Running it

```sh
node main.ts
```

It reads cubes from `$MAKEFUN_INPUT_DIR` (default `/input`), one
subdirectory per instance holding `cube.txt` (a 54-letter facelet string in
Kociemba order, faces U, R, F, D, L, B), and writes
`$MAKEFUN_OUTPUT_DIR/<id>/solution.txt` for each: moves separated by
whitespace, each a face letter (`U R F D L B`), optionally followed by `2`
for a half turn or `'` for a counter-clockwise quarter turn.

## Results (practice set)

| | this solver | house baseline (two-phase 1.0.0) |
|---|---|---|
| practice score | **662,198** | 564,967 |
| mean moves | 19.5 | 21.8 |
| wall time (10 cubes) | ~16 s | ~2 s |

Per cube (moves / points): i001 16/812500, i002 20/650000, i003 20/592000,
i004 21/555556, i005 19/767313, i006 20/592000, i007 20/592000,
i008 19/698615, i009 20/712000, i010 20/650000. All ten solved; both runs
byte-identical.

## License

MIT. See `LICENSE`.

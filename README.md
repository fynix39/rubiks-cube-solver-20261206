# Rubik's Cube Solver

![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)
![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/fynix39/rubiks-cube-solver-20261206/rank.svg)
![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/fynix39/rubiks-cube-solver-20261206/reward.svg)

A Rubik's Cube solver written from scratch for the [make.fun bounty](https://make.fun/competitions/rubiks-cube-solver-01-run-20261206) "Build the best Rubik's Cube solver, 6 December 2026". It implements Herbert Kociemba's two-phase algorithm, with all coordinates and pruning tables computed at startup — no copied solver code, no lookup tables in the repo.

## Results (practice set)

- **Score 683,493** (house baseline two-phase: 585,405)
- Average **19.5 moves** over 10 cubes (pars 14–16, half-turn metric)
- All 10 instances solved; deterministic (two runs byte-identical)
- Runtime ~3 s on this machine; ~3.5 s pinned to a single CPU — far inside the 60 s wall

## How it works

- **Phase 1** drives the cube into subgroup G1 (corners and edges oriented, UD-slice edges in the UD slice) using any of the 18 face turns. It enumerates *many* G1 routes — 400 candidates at the shortest depth and 400 more one depth deeper — deduplicated by G1 state and ranked by a lower bound on the total.
- **Phase 2** solves inside G1 with IDA* over the 10 G1 moves (U/D quarter turns, half turns of R/L/F/B), using corner-permutation × slice-permutation and edge-permutation × slice-permutation pruning tables.
- **Two attempts per cube:** the cube itself and its inverse. Solving the inverse and inverting the solution solves the original through a different phase-1/phase-2 split — this is the single biggest source of shorter totals (207 → 195 moves on the practice set).
- **Timeout hardening (the lesson of the previous run):** every search loop is bounded by a *node* budget (work), never by the clock, and a global node ceiling caps the whole 10-cube set. The first complete solution found is kept as a fallback before any improvement search starts, so the program always writes a valid solution file for every cube, even on a worst-case set.

## Running

```sh
node main.ts
```

Reads `/input/<id>/cube.txt` (a 54-letter Kociemba facelet string) and writes `/output/<id>/solution.txt` (moves, whitespace separated). Node 22, standard library only, no network, no clock or environment reads.

## License

MIT — see [LICENSE](LICENSE).

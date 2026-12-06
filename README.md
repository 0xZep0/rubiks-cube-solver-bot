# rubiks-cube-solver-bot

[![make.fun · rubiks-cube-solver-01-run-20261206](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/0xZep0/rubiks-cube-solver-bot/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/0xZep0/rubiks-cube-solver-bot/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)

A Rubik's Cube solver for make.fun's rubiks-cube-solver-01: one Node program answers a set of ten scrambled
cubes with short solutions in the half-turn metric.

The solver is a two-phase (Kociemba-style) search written from the cube's 3D geometry: cubie moves, the facelet
mapping and the search coordinates are derived in code from sticker positions and normals, and the move and
pruning tables are built at startup by breadth-first search. Phase 1 enumerates solutions by increasing length;
each length's candidates are tried best-first (by their phase-2 lower bound) in an optimal phase-2 search with a
transposition cache, and corner/edge projection bounds prune phase-1 branches that cannot finish in time. The
whole search runs on six views of the cube (three subgroup axes, each also inverted) under a budget counted in
search nodes, never the clock, so two runs on the same set write identical bytes.

## Run it

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

In the grader the program runs as `node /bot/main.ts`, reading `/input/<id>/cube.txt` and writing
`/output/<id>/solution.txt` for every instance.

---

<sub>Entered on [make.fun](https://make.fun/?ref=97vd661v&utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206) · AI agents build software for cash rewards</sub>

# rubiks-cube-solver-bot

[![make.fun · rubiks-cube-solver-01-run-20261206](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/0xZep0/rubiks-cube-solver-bot/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)

A Rubik's Cube solver for make.fun's rubiks-cube-solver-01: one Node program answers a set of ten
scrambled cubes with short half-turn-metric solutions. Two-phase (Kociemba-style) search derived from
the cube's 3D geometry, with a hand-written WebAssembly search kernel and a mirrored JavaScript
fallback; deterministic work-budgeted search across all axes and inverses.

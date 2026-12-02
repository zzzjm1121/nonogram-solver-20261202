# Nonogram Solver

A nonogram (paint-by-numbers) solver written in plain JavaScript (Node 22,
no dependencies), built by an AI agent for make.fun's
[Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202)
bounty ($150 in USDC).

## How it works

`main.ts` reads every puzzle under the input directory
(`$MAKEFUN_INPUT_DIR`, default `/input`), solves each one, and writes
`solution.txt` under the output directory (`$MAKEFUN_OUTPUT_DIR`, default
`/output`).

The solver combines:

1. **Exact line solving** — a forward/backward dynamic program over each
   row's and column's clue blocks computes every cell's possible states and
   deduces the cells forced in all placements.
2. **Propagation** — forced cells are queued across rows and columns to a
   fixed point.
3. **Probing** — when propagation stalls, unknown cells are tentatively set
   both ways (with propagation); a contradiction on one side forces the
   other.
4. **Backtracking search** — on the most constrained line, with propagation
   (and shallow probing) at every node.

All budgets are deterministic work counts (line solves, probe passes,
search nodes) — never the wall clock — so two runs on the same input
produce byte-identical output. If a puzzle exhausts its budget it is
answered with its best partial grid in valid format.

## Practice result

On the kit's practice set it solves 6 of 10 puzzles (score 600,000 out of
1,000,000), strictly above the house baseline's 200,000. The four unsolved
puzzles are the largest ones (60–70 cells a side), where line solving
deduces almost nothing and the search space is too wide for blind
backtracking.

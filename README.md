# Nonogram solver

Entry for make.fun's "Build the best nonogram solver, 2 December 2026".
`main.ts` (plain JavaScript, no dependencies) reads `/input/<id>/puzzle.txt` for a
set of 10 instances and writes `/output/<id>/solution.txt` for each.

## Approach

- **Exact line solving.** Each row/column is solved by forward/backward DP over its
  clue: a cell is forced when it takes the same value in every placement consistent
  with the known cells. This is exact (no enumeration), O(n·k) per line. An empty
  clue (`0`) forces the whole line empty and contradicts any known filled cell.
- **Constraint propagation.** Forced cells are propagated across rows and columns
  to a fixpoint, using a work queue seeded only with lines through changed cells.
- **Probing.** At the root, each unknown cell is tried both ways with propagation;
  a value that contradicts forces the other. Skipped on very open boards (more
  than 2000 unknowns after propagation), where it forces almost nothing.
- **Backtracking search.** When propagation stalls, branch on the line with the
  fewest valid placements (counted by a capped DP): whole-line placements when
  that count is small, otherwise the most balanced unknown cell of that line.
  Fully deterministic: fixed ordering, no clock, no randomness, no environment.
- **Node budget.** A deterministic per-puzzle search-node cap (1200) keeps the
  whole run inside the 60s wall: a puzzle that exceeds it is answered with its
  partial grid instead of risking a timeout (which would void the whole run).

## Practice result

600,000 / 1,000,000 on the practice set (6 of 10 instances solved, in ~11s):
i001–i006 pass; i007–i010 (the 60–70 puzzles) are not solved. Their clues are
many short blocks, so line solving forces ~0 cells and probing ~1 cell, and the
search tree is far beyond the node budget. Measured: even the most constrained
line of i007 has 20,992 valid placements (i009: 72,704; i010: 133,120), so
whole-line placement branching can never trigger and single-cell branches
propagate almost nothing. The house baseline scores 200,000 on
the same set (i001, i003 only). Solving the 60–70 puzzles would need a
different architecture (constructive / local search over row placements with
column repair), not more backtracking.

## Correctness

The line solver was validated against brute-force enumeration on 20,000 random
lines (0 mismatches) and on the kit's practice lines. A second, independently
written DP line solver supplied for cross-checking turned out to be wrong on
28% of random lines (and 3 of its 5 test cases, including one wrong expected
value) and was not used.

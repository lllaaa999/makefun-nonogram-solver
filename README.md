# Nonogram SAT/CDCL Solver

A deterministic, zero-dependency Node.js 22 nonogram solver built for the make.fun "Build the best nonogram solver, 2 December 2026" bounty.

## Approach

- **Regular-Automaton SAT Encoding**: Each row and column clue is modeled as a nondeterministic finite automaton (NFA) over filled/empty states, pruned via forward-backward reachability. Encoding transitions and cell supports into CNF ensures unit propagation achieves full line-level Generalized Arc Consistency (GAC).
- **MiniSat-style CDCL**: Two-watched literals with blocking literals, 1-UIP conflict analysis with clause minimization, VSIDS variable ordering, phase saving, Luby restarts, and LBD-based clause database reduction with in-place garbage collection.
- **Bounded Memory & Deterministic Budget**: Enforces a hard soft-cap on learnt clause storage (`LEARNT_SOFT`) to prevent memory exhaustion, and allocates work budgets strictly by deterministic work units (watch traversals) sorted by puzzle area—never reading wall clock or PRNGs.

## Practice Set Results

Verified with `node --max-old-space-size=384 main.ts` (two consecutive runs, byte-identical outputs, exit code 0):
- **Solved**: 6 / 10 (`i001`–`i006` solved; `i007`–`i010` 60–69 grids hit the deterministic budget)
- **Wall time**: 32.54s / 32.79s (budgeted at `GLOBAL_BUDGET = 2.8e8` work units for safe margin inside the 60s sandbox wall)

## Running

```bash
node main.ts
```

Environment variables:
- `MAKEFUN_INPUT_DIR` (default: `/input`)
- `MAKEFUN_OUTPUT_DIR` (default: `/output`)

## License

MIT

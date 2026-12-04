# Nonogram Solver

Deterministic, zero-dependency Node.js 22 nonogram solver for the make.fun bounty.

## Approach

- **Exact Line-DP Preprocessing** (`O(k·n)`): fixes all line-deducible cells and extracts valid block start domains.
- **Scaled-Probability Turbo BP + Hard-Core Probe**: zero-allocation forward-backward marginals (`damp 0.3 → 0.55`) with multi-threshold core extraction (`|llr| ≥ T`) → exact Line-DP → tiny Order-CDCL.
- **CSR Binary/Ternary Order-Encoding CDCL + Compressed-NFA Fallback**: pure order encoding `A(j,p) = [start(j) ≤ p]` (all original clauses binary/ternary) on immutable `Int32Array` CSR watches with Glucose LBD EMA restarts and recursive minimization; two-pass deterministic work budget (`GLOBAL_BUDGET = 4.5e8`, `LEARNT_SOFT = 6e6`) with full-GAC Compressed-NFA fallback.

## Benchmarks (`node --max-old-space-size=384 main.ts`)

- **Practice (`i001`–`i010`)**: 10/10 solved (1,000,000), ~1.1s, byte-identical across runs.
- **Held-out synthetic sets (130 unseen puzzles + 10 edge cases)**: 126/130 unseen + 10/10 edge cases (40/40 on `practice` + `syn1`–`syn3` in 0.8–1.1s/set).

## Run

`node main.ts` (uses `MAKEFUN_INPUT_DIR` and `MAKEFUN_OUTPUT_DIR`, defaulting to `/input` and `/output`).

## License

MIT

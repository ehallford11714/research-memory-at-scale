# Reasoning Memory at Scale

**kineteq.ai research • 22 December 2026**

This is the standalone replication archive. Start with Reasoning-Memory-at-Scale.pdf. Reasoning-Memory-Calculator.html opens in a local browser without network access. It illustrates the contracts, using integer arithmetic for large payloads.

## Contents

- paper/ contains XeLaTeX source, generated vector figures and the tables used in the paper.
- lean/ contains the proofs, manifest and source-level validation log. See lean/README.md for the audit procedure.
- DEPTH-PROTOCOL.md and depth-digests.txt record the internal design, prediction table and inference program. These digests check consistency. They are not an external timestamp or third-party registration.
- results/depth/ holds ideal forecasts, raw predictions, aggregate CSVs, input tokens and diagnostics. The three snapshots are distributed separately by the model authors. No weights are bundled.
- code/depth/README.md gives instructions for raw inference and checking the prediction tables. code/depth/CONTROLS.md documents the post hoc Granite diagnostic. The independent checker uses only the standard library.
- code/graphs.py solves the finite scalar conflict graphs. The code for the depth experiment is under code/depth/. Paths in the scripts are relative to this directory.

## Reproduce without downloading weights

Use Python 3.12 in a clean environment. Keep assertions enabled. Run in a working copy. The commands below overwrite derived tables and figures, leaving archived raw observations in place.

~~~sh
sha256sum --check --quiet SHA256SUMS
python -m pip install numpy==2.3.5 pandas==2.2.3 matplotlib==3.10.8
sha256sum --check depth-digests.txt
python -B code/graphs.py
python -B code/depth/growth.py
python -B code/depth/scale.py
python -B code/depth/analyze.py
python -B code/depth/check.py
python -B code/depth/report.py
python -B code/depth/posthoc.py
cd paper
sh build.sh
~~~

The paper needs XeLaTeX, Latin Modern Math, Latin Modern Mono and the packages listed in preamble.tex. It uses Liberation Serif and IBM Plex Sans when installed. Matplotlib uses IBM Plex Sans and falls back to DejaVu Sans. A different font installation or TeX version can change line breaking. The PDF includes searchable text. Export metadata may differ on regeneration.

## Predictions and later analyses

The main comparison uses the 21 positive-depth settings per model with equal weights. The common root is reported separately. The inputs and settings overlap. The observations are a finite enumeration, not repeated independent trials. The theory predicts the ideal transcript cost. All model estimates use their own responses on their own branches.

The partial-assignment recurrence and permanent saturation result, the allocation and scale examples through 10T, correctness frontiers, comparisons limited to cells where forecasts differ, and numerical replay follow-ups were added after the original design. They are not additional prespecified benchmark wins. No 10T model was run.

- scales.csv and lookup.csv give exact decimal payloads and indexed examples. The columns age2, age4 and age10 give first saturation depth under delayed word lookup.
- growth.csv enumerates new-address counts. unary-example.csv covers a million locations with at most 65 transcript states in the illustrated run.
- coverage.csv describes the maximum number of fully correct inputs for budgets from zero to six bits. accuracy-frontier.csv compares those optima with each model. This calculation allows a new unrestricted decoder. It does not optimize a transformer cache.
- cells.csv retains all graph witnesses, binary counts, scalar counts and accuracy metrics. summary.csv includes pooled and condition-specific means. checks.txt records the independent consistency checks.
- granite-replay-sensitivity.csv substitutes the 24 matched fresh-prefill scores into the original Granite table and recomputes the costs. Only a final digit changed, so there is no unobserved downstream route to fill. This diagnostic is not a complete rerun under a second runtime configuration.

The paper distinguishes (i) per-input messages needed to preserve a task, (ii) packed payload necessary to transmit an arbitrary array of weights and (iii) storage under a particular implementation. The first two assume a free shared decoder. The third depends on the layout, execution order and hardware. None of these alone gives a measured peak memory requirement.

# Granite replay diagnostic

The archived replay compares a shared prefix tree against a fresh batch of complete prompts. Several things change at once, including the number of sequences, prompt length per call, and use of a stored prefix. This post hoc check holds the input tokens fixed to see which differences can also appear under simpler schedules.

## Reproduce the check

Use the inference environment in `code/depth/README.md` from the archive root. Keep the archived Granite configuration, prompts, observations and replay under `results/depth/granite/`. Only the Granite weights are needed. If those weights are already in another location, replace `weights` with that directory.

```sh
python code/depth/fetch.py --weights weights granite
python -B code/depth/isolate.py --weights weights --output granite-rerun.csv
```

The script refuses to replace an existing output. Its default destination on a clean run is `results/depth/granite/controls.csv`. Compare the eight rerun rows to that file. The comparison concerns the probability of digit 1 conditional on the two allowed digits. Different CPU builds and batching can affect the values.

## What each row means

The histories are exactly the eight selected for the earlier replay. The request is A four times. The first three answers are copied from the archived greedy trajectory even if a diagnostic call would have selected a different answer. This keeps the fourth request identical in every arm. The script checks that tokenizing the complete text yields the same IDs as joining the chunks.

- `cached` and `fresh` are the two original measurements from `replay.csv`.
- `solo` sends the 65-token input as one sequence in a single call.
- `chunked` sends that sequence alone as 53 tokens followed by three groups of four, with no cloning.
- `original` and `duplicate` begin as two independently processed copies of the same 53-token prefix in sequence slots 0 and 2. After this first call, the prefix in slot 0 is copied to slot 1, giving `clone`. The three slots then receive identical four-token chunks together. The three final columns of probabilities for these arms refer to the fourth request.

Each new arm includes both raw digit logits. `solo_chunk_gap` and `chunk_original_gap` are absolute differences at the final request. `root_duplicate_gap` compares the two independent prefixes before any copying. The maximum clone and duplicate gaps each compare the indicated slot with slot 0 across all three continuation calls. The logit versions take the maximum over both digits as well.

The decoder normally reads the logits at each sequence's final token index in the batch. The diagnostic also reads the same two entries from the densely packed output matrix. The difference is recorded as `packed_max_gap` across `packed_checks` individual digit comparisons. A disagreement triggers an error. These checks address output indexing and copying on the tested inputs. They cannot establish behavior for every branch or isolate a particular numerical kernel. The primary analysis continues to use the original observations.

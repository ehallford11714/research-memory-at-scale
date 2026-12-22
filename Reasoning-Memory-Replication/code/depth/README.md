# Depth, branching and retained distinctions

Run the commands below from the extracted archive root, the directory containing `DEPTH-PROTOCOL.md`, `code/`, `paper/` and `results/`. The depth experiment uses 64 six-bit histories, all public branches through three transitions and three frozen Q4_K_M checkpoints. The protocol and hashes document the internal design. They provide no external timestamp.

## Audit the archive without model weights

Python 3.12 and its standard library suffice for the independent check. On Linux, verify the design digests first. Keep Python assertions enabled for all commands.

```sh
sha256sum --check depth-digests.txt
python3.12 -B code/depth/check.py
```

Use `--model granite`, `--model q4` or `--model q8` to check one model. Use `--root PATH` for another directory containing the same results layout. The checker enumerates action words afresh, recomputes the ideal table and follows each model's recorded greedy feedback. It checks the set of visited paths, the conversion from logits to probabilities, accuracy, partition disagreements and coloring witnesses. It also checks archived prompt strings, data digests and replay arithmetic when supplied. It cannot independently validate a model forward pass or re-tokenize the prompt.

The graph check distinguishes the bit minimum from the exact alphabet size. A valid coloring gives an upper bound. A valid clique gives a lower bound. When the two bounds have different bit widths, the checker tries to rule out the next smaller width by exhaustive search. The default cap is 20,000 search nodes per decision. An unresolved bit minimum stops the audit. An unresolved symbol minimum is marked as an upper bound. Increase `--node-cap` if needed.

## CPU environment

The inference run used CPython 3.12.16 on x86-64 Linux with llama-cpp-python 0.3.38. The following commands specify the same CPU wheel and its SHA-256 digest. The table analysis uses the standard library and `code/graphs.py`. The report needs the plotting stack. No PyTorch installation is needed for this experiment.

```sh
python3.12 -m venv .venv-depth
. .venv-depth/bin/activate
python -m pip install numpy==2.3.5 pandas==2.2.3 matplotlib==3.10.8
python -m pip install diskcache==5.6.3 Jinja2==3.1.6 MarkupSafe==3.0.4 typing-extensions==4.16.0
python -m pip install 'https://github.com/abetlen/llama-cpp-python/releases/download/v0.3.38/llama_cpp_python-0.3.38-py3-none-manylinux2014_x86_64.manylinux_2_17_x86_64.whl#sha256=9a27213ff2b65614f3a25d87cf1721829588ed475650e84ded16a8dedb033426'
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export MPLBACKEND=Agg
```

On a different platform, install a compatible CPU build of `llama-cpp-python==0.3.38`. If pip builds from source, provide a C/C++ compiler and CMake. Hardware, kernel selection and the order of floating-point reductions can change probabilities near decision boundaries. Record the actual environment and inspect the replay differences.

## Rebuild tables from saved scores

Run these commands in a working copy because the analysis and report regenerate output files. The first command checks a second derivation by splitting partial assignments. It writes growth.csv and unary-example.csv. The second writes `results/depth/cells.csv` and `results/depth/summary.csv`. The last command regenerates manuscript exhibits.

```sh
python code/depth/growth.py
python code/depth/analyze.py
python code/depth/check.py
python code/depth/report.py
```

The single-model option to `analyze.py` rewrites the aggregate CSVs with only the selected checkpoint. Rebuild the full tables before generating the combined report.

## Reproduce inference in a fresh workspace

Start from the original archive root with the virtual environment active. This block copies only code, manuscript sources and the design record into a new directory. It creates the ideal predictions before any inference and checks them against the archived design digest. Leave the original results untouched.

```sh
set -eu
archive="$PWD"
work="$(mktemp -d)"
cp -R code paper DEPTH-PROTOCOL.md depth-digests.txt "$work/"
cd "$work"
printf 'Rerun directory %s\n' "$work"
python code/depth/design.py
sha256sum --check depth-digests.txt
```

Use a local filesystem with room for 9,070,367,072 bytes of weights (8.45 GiB), plus the environment and outputs. Choose a weights directory on a filesystem that supports hard links. Run one checkpoint at a time. The largest file is about 5.03 GB and the runtime needs additional memory for context and batch buffers.

| Key | Model | File size in bytes |
| --- | --- | ---: |
| `granite` | IBM Granite 3.3 2B Instruct | 1,545,303,328 |
| `q4` | Qwen3 4B | 2,497,280,256 |
| `q8` | Qwen3 8B | 5,027,783,488 |

The two Qwen keys denote parameter scales. All three model files use the same Q4_K_M quantization label. The files are excluded from the archive. `models.json` specifies the public repository, immutable revision, filename, byte count and SHA-256 digest for each file.

```sh
weights="$work/weights"
python code/depth/fetch.py --weights "$weights"
python code/depth/fetch.py --verify-only --weights "$weights"
```

The downloader calls curl over HTTPS for missing files only. It checks the size and digest before publishing each file atomically. It refuses to replace an existing file and rejects symbolic links. If a file fails verification, choose another directory or inspect the existing file before moving it. The `--verify-only` option operates offline without creating directories. To select a subset, append the desired keys, for example `python code/depth/fetch.py granite q4`. The default directory is `weights/` relative to the current working directory.

Use the settings recorded separately for each original run. The following command reads only the thread and group counts from the original model configurations. Each new process verifies its checkpoint and runs with CPU inference, no GPU layers, a 3,072-token unified context, 256 sequence slots and batches of at most 1,024 tokens.

```sh
python - "$archive" "$weights" <<'PY'
import json
from pathlib import Path
import subprocess
import sys

archive = Path(sys.argv[1])
for key in ('granite', 'q4', 'q8'):
    cfg = json.loads((archive/'results'/'depth'/key/'config.json').read_text())
    subprocess.run([sys.executable, 'code/depth/run.py', key,
                    '--weights', sys.argv[2], '--threads', str(cfg['threads']),
                    '--group', str(cfg['group'])], check=True)
PY
python code/depth/growth.py
python code/depth/analyze.py
python code/depth/check.py
python code/depth/report.py
```

For a single run, the CLI form is `python code/depth/run.py granite --weights weights --threads 8 --group 3`. The group size counts histories decoded together and can be 1, 2 or 3. An interrupted run can leave partial CSVs. The runner refuses to reuse an existing model output directory. Preserve the incomplete directory separately before restarting. The presence of `config.json` signals the end of inference and replay.

## How to interpret the files

- `prior.csv` gives the ideal reader forecast for each cell. The root is shared once per model. The primary comparison gives each of the 21 positive-depth cells equal weight and reports absolute error in bits and the number of exact bit predictions. Baselines use six bits or the smaller of six and the leaf count.
- Each model's `inputs.csv` holds the prompt and token IDs. The IDs include the initial request `A=`. History 0 is 000000 and history 63 is 111111, with A the most significant bit.
- `observations.csv` stores both digit logits and the probability of 1 conditional on the next digit being 0 or 1. The model emits 1 only above 0.5. A path such as `ABF` names requested letters. Distinct public branches can share that same request history. The controller computes addresses and the model supplies digits. In feedback mode, the ideal and measured trajectories use their own previous digits.
- `replay.csv` compares 24 cached reads with fresh prefills of the same text. The replay keeps earlier digits fixed. `config.json` records checkpoint identity, environment, execution settings, file digests and replay diagnostics.
- `cells.csv` distinguishes the complete response tree from its terminal answers. Exact code counts are the number of distinct output rows. Fixed-length bits are the ceiling of the base-two logarithm of that count. A split pair shares an ideal row but has different measured rows. A merged pair does the reverse. Full accuracy requires every response to match the ideal tree. Terminal accuracy averages over histories and terminal action words, retaining multiplicity when paths coincide.
- For probability preservation, two histories conflict if any aligned probability differs by more than twice the 0.05 tolerance. The fields `colors` and `clique` provide witnesses. The separate `certified` flag checks whether this conflict graph agrees with the ideal partition. It is possible for the bit forecast to be correct even when this stronger test fails.

The quantity measured is the size of a fixed-length message that enables an unrestricted shared reader to reproduce the specified response table. The calculation excludes the reader, working storage and inference cost. It gives no direct estimate of cache bytes, deployable speedups or reasoning ability outside this finite task.

## Additional diagnostics

The partial-assignment recurrence was added during the run. For each transcript, growth.csv gives a histogram of the distinct new addresses at the next depth. The notation 2=3 means three parents each expose two new addresses. unary-example.csv is a mathematical illustration on a larger address space, without a neural reader. No alternative fit was used to generate the primary predictions. Within-table diagnostics and comparisons restricted to settings where baselines disagree are descriptive. Distinct transcripts, the bits needed after rounding, the membership of response classes and the correctness of complete answers can all differ.

Before the full sweep finished, two separate single-source throughput checks ran on the first Granite history with alternate CPU thread settings or a locally compiled backend. Their scores were discarded. No timings or scores from those checks enter the study. Raw observations and the isolated replay are produced by run.py. Model configurations include the actual backend features.

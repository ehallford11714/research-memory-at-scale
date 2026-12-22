# Reasoning Memory at Scale

**kineteq.ai research**  
Lean 4.24.0, mathlib commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7

## Verification

Use Python 3.10+ and Lean's elan toolchain manager. Initial provisioning needs network access for Lean and the pinned dependencies. From this directory run

~~~sh
lake exe cache get
lake env python3 verify.py
~~~

The driver recompiles the 14 mathematical modules sequentially in a fresh temporary directory. It verifies the list of all 181 named results against Audit.lean, invokes Lean to inspect their axiom dependencies, and fails on warnings, errors, unexpected dependencies or an inventory mismatch. The included verification.txt records source SHA-256 digests, the toolchain and every reported dependency. This run used a provisioned local cache. You can also run lake build and then lake env lean Audit.lean. The file Audit.lean contains commands for checking the 14 modules and contributes no theorem of its own.

## Reading order

| Source | Count | Check |
| --- | ---: | --- |
| ShadeMemory | 6 | A code admits a scalar reader exactly when conflicting states get different codes. |
| Costs | 16 | Fixed-length bits, chromatic number, clique witnesses and perturbation. |
| Index | 10 | Exact and Boolean responses, delayed and repeated indexing. |
| Depth | 17 | Fixed address sets, radix paths and the half-unit tolerance boundary. |
| Branch | 20 | Tree shape, noisy scores, sufficient conditions for transfer and strict thresholds. |
| Trace | 3 | Agreement on the reached addresses is equivalent to equality of adaptive transcripts. |
| Adaptive | 7 | The number of classes follows by summing a constant weight over each fiber. |
| Frontier | 11 | Exact encoder existence, minimum message and scalar transfer. |
| Growth | 21 | Extensions, bounds on bit growth, permanent saturation and its deadline. |
| Band | 24 | Independent words, bit probes, packed bytes, saturation depths from 1B to 10T. |
| Capacity | 5 | All integer widths from zero to the smaller of the weight bit count and number of binary outputs can occur. |
| Residency | 7 | Specified rectangular KV fields and simultaneous tree allocation. |
| Scale | 24 | Joint, derived, tied and singleton cases. Exact 10T weights and an independent transcript. |
| Fidelity | 10 | Whole-transcript accuracy through coverage of target classes. Exact uniform-class frontier and strict-majority lower bound. |

The names in the first column are filenames without the .lean suffix. ShadeMemory, Costs and Index are prior Shade Theory foundations. This package is self-contained apart from the toolchain and mathlib. No other paper, data set or model is needed to verify the proofs.

## What is proved at ten trillion

Band.through_10T applies to every positive P up to 10^13 at any positive integer precision. Band.ages_10T and Band.binary_boundary_10T certify the transition points. Scale.tenT_4, tenT_8, tenT_16 and tenT_32 give payload amounts in bytes. Scale.tenT_16_joint_bytes adds an independent class among 36 choices. Capacity.ten_trillion proves the attainable range for a 40-question binary interface at this parameter count. The general inequalities also apply above 10T. The numerical statements use integer arithmetic and symbolic cardinality arguments. They allocate no such model.

The adaptive reader is deterministic, starts at a fixed address, and uses only the current address, bit and public action for the next address. Its complete output includes each public prefix. The fixed-width encoder loses access to the source after the message is formed. Every assignment of bits must be supported. The scale argument requires arbitrary independent weight patterns for full payload recovery. The proofs establish no empirical model properties or physical accelerator minimum. The scripts, logits, numerical examples, plots, entropy interpretation and browser calculator are outside the kernel audit.

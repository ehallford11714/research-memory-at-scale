# Reasoning Memory at Scale

kineteq.ai research, 22 December 2026. Preprint, Lean proofs, and replication archive.

Paper: [Reasoning-Memory-at-Scale.pdf](Reasoning-Memory-at-Scale.pdf)

## Takeaways

The paper separates three questions: what must stay in memory, which entry a reader should consult now, and what evidence shows that the lookup was used correctly.

- Timing a KV read can change how long a small model stays correct. Favoring the requested bank raised perfectly correct prefixes from **36.77%** to **52.73%**, and fully correct eight-hop paths from **128** to **204** of 512. Endpoint accuracy was inconclusive. The opposite phase hurt.
- Resetting query history alone did not raise pooled complete-path accuracy. With history cleared, enforcing a known one-to-one rule across four queries raised complete eight-step accuracy from **67.77%** to **98.24%** (503 of 512 paths). That gain uses extra constraint information a direct parser already has.
- A greedy mistake need not mean the scores lost the right assignment. Cross-query decoding recovered paths that greedy readout missed.
- Preserving all eight steps of a permutation family needs **ten bits**; the endpoint alone needs four. A smaller code can hide errors or erase correct answers, so width is not a correctness certificate.
- On three quantized 2B–8B models, an ideal branching-width forecast matched **28 of 63** binary widths, versus 27 for a capped leaf count. Folding 27 paths from six facts to two saved two bits on all three checkpoints; ideal access predicted four.
- At \(10^{13}\) parameters, a 16-bit weight payload is 20 decimal TB. Parameter count alone does not determine response memory.

The maps are short, explicit, and solvable by a program. The controller supplies bank, phase, and previous answer. Lean checks the finite mathematical claims, not transformer addressing or device memory.

## Layout

| Path | Contents |
| --- | --- |
| `Reasoning-Memory-Lean/` | Lean modules and the axiom audit |
| `Reasoning-Memory-Replication/` | Paper source, calculator, depth study, code, and results |
| `*.zip` | Original Lean and replication archives |

See the nested READMEs for rebuild and reproduction commands. Model weights are not included.

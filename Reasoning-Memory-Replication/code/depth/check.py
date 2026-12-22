"""Audit depth tables from recorded two-logit predictions, without inference.

From the archive root, run python code/depth/check.py [--model granite|q4|q8].
No experiment modules are imported. Every public action word is followed
from the root twice, once with the source bits and once with recorded
greedy outputs. This checks arithmetic and routing, not the model weights.
"""
import argparse
import csv
import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

MODELS = ('granite', 'q4', 'q8')
LETTERS = 'ABCDEF'
X = tuple(itertools.product((0, 1), repeat=6))
H = range(len(X))
PAIRS = tuple(itertools.combinations(H, 2))
CELLS = [('fixed', 1, 0)] + [(mode, b, d) for mode in ('fixed', 'fold', 'feedback')
                             for b in range(1, 4) if mode != 'fold' or b == 3
                             for d in range(1, 4)]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def table(path, fields, models=None):
    out = {}
    with path.open(encoding='utf-8', newline='') as stream:
        reader = csv.DictReader(stream)
        for line, r in enumerate(reader, 2):
            if models is not None:
                require(r['model'] in MODELS, f'{path}:{line} unknown model')
                if r['model'] not in models:
                    continue
            k = tuple(int(r[f]) if f in ('i', 'b', 'd') else r[f] for f in fields)
            require(k not in out, f'{path}:{line} duplicate {k}')
            out[k] = r
    return out


def coverage(rows, expected, where):
    delta = set(rows).symmetric_difference(expected)
    if delta:
        k = next(iter(delta))
        raise ValueError(f'{where} {"extra" if k in rows else "missing"} row {k}')


def compare(row, where, tol=1e-11, **fields):
    for f, expected in fields.items():
        actual = float(row[f])
        require(math.isclose(actual, expected, abs_tol=tol, rel_tol=0),
                f'{where} {f}: got {actual}, expected {expected}')


def width(n):
    # Smallest k for which all n classes fit in k bits.
    return next(k for k in range(7) if 0 < n <= 2**k)


def words(b, d):
    return tuple(w for n in range(d+1) for w in itertools.product(range(b), repeat=n))


def ideal(cell, row):
    mode, b, d = cell
    actions = words(b, d)
    traces, counts = [], []
    for i, bits in enumerate(X):
        touched, values = set(), []
        for word in actions:
            if mode == 'feedback':
                j = 0
                for a in word:
                    j = (b*j + bits[j] + a) % 6
            else:
                # Convert the entire public word to a radix address before folding.
                j = sum(a*b**k for k, a in enumerate(reversed(word))) % (2 if mode == 'fold' else 6)
            values.append(bits[j])
            touched.add(j)
        traces.append(tuple(values))
        counts.append(len(touched))
        # Each free bit doubles the number of inputs compatible with this trace.
        mask = sum(32 >> j for j in touched)
        for k in range(i):
            require((traces[i] == traces[k]) == (((i ^ k) & mask) == 0),
                    f'{cell} cylinder mismatch for {i},{k}')
    n = len(set(traces))
    m = len({x[-b**d:] for x in traces})
    require(sum(2**k for k in counts) == n*len(X), f'{cell} adaptive count')
    compare(row, cell, leaves=b**d, nodes=len(actions), min_R=min(counts),
            mean_R=sum(counts)/len(X), max_R=max(counts), trace_codes=n, bits=width(n),
            terminal_codes=m, terminal_bits=width(m), raw_leaves=min(6,b**d), all_bits=6)
    return actions, traces


def read_logits(folder):
    raw = table(folder/'observations.csv', ('i', 'path'))
    prob = {}
    for (i, path), row in raw.items():
        key = (i, path)
        z, o, p = (float(row[k]) for k in ('zero','one','p'))
        require(math.isfinite(z) and math.isfinite(o) and 0 <= p <= 1,
                f'{folder} invalid logits or probability at {key}')
        # Stable two-way softmax, independent of the runner's direct logistic formula.
        a, b = math.exp(z-max(z,o)), math.exp(o-max(z,o))
        require(math.isclose(p, b/(a+b), abs_tol=0, rel_tol=2e-14)
                and (p > .5) == (o > z), f'{folder} softmax or greedy mismatch at {key}')
        prob[key] = p
    return prob


def follow(cell, actions, prob, used):
    mode, b, _ = cell
    result = []
    for i in H:
        readings = []
        for word in actions:
            path = 'A'
            for a in word:
                bit = int(prob[i, path] > .5)
                offset = bit if mode == 'feedback' else 0
                j = b*LETTERS.index(path[-1]) + a + offset
                path += LETTERS[j % (2 if mode == 'fold' else 6)]
            used.add((i, path))
            readings.append(prob[i, path])
        result.append(tuple(readings))
    return result


def conflict(x, y):
    # Use exact binary64 comparison near the strict 2*0.05 boundary.
    for a, b in zip(x, y):
        gap = abs(a-b)
        if abs(gap-.1) < 1e-14:
            if abs(Fraction(a)-Fraction(b)) > 2*Fraction(.05):
                return True
        elif gap > .1:
            return True
    return False


def colorable(adj, clique, limit, budget):
    """Bounded backtracking for a decision problem. None means unfinished.

    Fix the clique colors by symmetry. Each other color is introduced only
    in first-use order. Branch on the vertex with fewest available colors.
    """
    if len(clique) > limit:
        return False
    left = set(H).difference(clique)
    colors = dict(zip(clique, range(len(clique))))

    def visit(count):
        nonlocal budget
        if not left:
            return True
        if not budget:
            return None
        budget -= 1
        best = (-1, -1)
        for v in left:
            forbidden = {colors[w] for w in adj[v] if w in colors}
            if len(forbidden) == limit:
                return False
            key = len(forbidden), len(adj[v])
            if key > best:
                best, selected, banned = key, v, forbidden
        left.remove(selected)
        for c in range(min(limit, count+1)):
            if c in banned:
                continue
            colors[selected] = c
            feasible = visit(max(count, c+1))
            del colors[selected]
            if feasible is not False:
                left.add(selected)
                return feasible
        left.add(selected)
        return False

    return visit(len(clique))


def probability_certificate(where, row, values, budget):
    colors = list(map(int, row['colors'].split()))
    clique = list(map(int, row['clique'].split()))
    k, bits = int(row['prob_codes']), int(row['prob_bits'])
    require(len(colors) == len(X) and 1 <= k <= len(X)
            and set(colors) == set(range(k)) and width(k) == bits, f'{where} color labels')
    require(0 < len(clique) == len(set(clique)) and set(clique) <= set(H),
            f'{where} clique vertices')
    adj = [set() for _ in H]
    for i, j in PAIRS:
        if conflict(values[i], values[j]):
            adj[i].add(j)
            adj[j].add(i)
            require(colors[i] != colors[j], f'{where} invalid color at {i},{j}')
    for i, j in itertools.combinations(clique, 2):
        require(j in adj[i], f'{where} missing clique edge {i},{j}')

    # A bit optimum can be certified with a smaller clique than the
    # number of colors. A feasible coloring alone proves only an upper bound.
    direct = width(len(clique)) == bits
    if not direct:
        answer = colorable(adj, clique, 2**(bits-1), budget)
        require(answer is not None, f'{where} inconclusive bit search at node cap {budget}')
        require(not answer, f'{where} a smaller bit width suffices')
    if k == len(clique) or (not direct and k-1 == 2**(bits-1)):
        return direct, True
    answer = colorable(adj, clique, k-1, budget)
    if answer is not False:
        reason = 'search limit' if answer is None else 'smaller coloring exists'
        print(f'{where} probability code count {k} is an upper bound only ({reason})')
    return direct, answer is False


def measure(key, row, ideal_rows, measured, cap):
    _, _, b, d = key
    size = b**d
    digits = [tuple(int(p > .5) for p in ps) for ps in measured]
    correct = sum(x == y for x, y in zip(ideal_rows, digits))
    hits = sum(x == y for u, v in zip(ideal_rows, digits)
               for x, y in zip(u[-size:], v[-size:]))
    split = merged = 0
    for i, j in PAIRS:
        same, observed = ideal_rows[i] == ideal_rows[j], digits[i] == digits[j]
        split += same and not observed
        merged += observed and not same
    n, m = len(set(digits)), len({v[-size:] for v in digits})
    a, e = len(set(ideal_rows)), len({v[-size:] for v in ideal_rows})
    compare(row, key, trace_codes=n, bits=width(n), terminal_codes=m, terminal_bits=width(m),
            ideal_codes=a, ideal_bits=width(a), ideal_terminal_codes=e, ideal_terminal_bits=width(e),
            terminal_accuracy=hits/(size*len(X)), full_accuracy=correct/len(X),
            split_pairs=split, merged_pairs=merged)
    direct, exact = probability_certificate(key, row, measured, cap)
    return width(n), width(a), direct, exact


def check_provenance(folder, model, prob):
    """Cross-check archived metadata and replay arithmetic when supplied."""
    cfg_file = folder/'config.json'
    cfg = json.loads(cfg_file.read_text()) if cfg_file.exists() else None
    if cfg is not None:
        spec = json.loads(Path(__file__).with_name('models.json').read_text())[model]
        require(all(cfg[k] == v for k,v in spec.items()), f'{model} checkpoint identity')
        compare(cfg, model, rows=len(prob), histories=len(X))
        require(cfg['zero'] != cfg['one'], f'{model} digit IDs')
        for field, f in [('inputs', folder/'inputs.csv'), ('data', folder/'observations.csv'),
                         ('prior', folder.parent/'prior.csv')]:
            require(hashlib.sha256(f.read_bytes()).hexdigest() == cfg[field], f'{model} {f} hash')
    if (folder/'inputs.csv').exists():
        inputs = table(folder/'inputs.csv', ('i',))
        coverage(inputs, ((i,) for i in H), 'prompts')
        for i in H:
            prompt = ('Copy the value of each requested letter from the table. '
                      'Answer each with 0 or 1.\nTable:\n')
            prompt += ''.join(f'{letter}={x}\n' for letter, x in zip(LETTERS, X[i]))
            r = inputs[i,]
            tokens = list(map(int, r['tokens'].split()))
            require(r['text'] == prompt+'Requests:\n' and tokens and min(tokens) >= 0,
                    f'{model} malformed input {i}')
    if cfg is not None or (folder/'replay.csv').exists():
        rows = table(folder/'replay.csv', ('i', 'path'))
        samples = set()
        for i in range(0,64,9):
            paths = [path for j,path in prob if i == j and len(path) == 4]
            samples.update((i,p) for p in ('A', min(paths), max(paths)))
        coverage(rows, samples, f'{model} replay')
        errors, flips = [], 0
        for key, r in rows.items():
            p, q = prob[key], float(r['fresh'])
            require(0 <= q <= 1, f'{model} invalid replay {key}')
            errors.append(abs(p-q))
            flip = (p > .5) != (q > .5)
            flips += flip
            compare(r, key, cached=p, error=errors[-1], disagree=flip)
        if cfg is not None:
            compare(cfg, model, replay_max=max(errors), replay_flips=flips)
        print(f'{model} replay: {flips}/{len(samples)} flips, max gap {max(errors):.6g}')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root', type=Path, default=Path('results/depth'))
    p.add_argument('--model', choices=MODELS)
    p.add_argument('--node-cap', type=int, default=20000, help='Per coloring decision')
    args = p.parse_args()
    require(args.node_cap > 0, 'Node cap must be positive')
    models = [args.model] if args.model else MODELS
    prior = table(args.root/'prior.csv', ('mode','b','d'))
    coverage(prior, CELLS, 'prior')
    frozen = {cell: ideal(cell, prior[cell]) for cell in CELLS}
    rows = table(args.root/'cells.csv', ('model','mode','b','d'), models)
    coverage(rows, ((model,*cell) for model in models for cell in CELLS), 'cells')
    for model in models:
        folder = args.root/model
        prob = read_logits(folder)
        used = set()
        errors = {'ideal': [], 'raw_leaves': [], 'all_bits': []}
        direct = exact = 0
        for cell, (actions, truth) in frozen.items():
            key = model, *cell
            scores = follow(cell, actions, prob, used)
            n, a, tight, count = measure(key, rows[key], truth, scores, args.node_cap)
            direct += tight
            exact += count
            _, b, d = cell
            if d:
                for name, pred in zip(errors, (a, min(6,b**d), 6)):
                    errors[name].append(abs(n-pred))
        coverage(prob, used, f'{model} observations')
        check_provenance(folder, model, prob)
        print(f'PASS {model}: {len(used)} paths, {len(CELLS)} cells, probability bits '
              f'certified by {direct} cliques and {len(CELLS)-direct} searches, '
              f'{exact}/{len(CELLS)} probability code counts certified')
        for name, err in errors.items():
            print(f'  {name}: MAE {sum(err)/len(err):.6f} bits, hits {err.count(0)}/{len(err)}')


if __name__ == '__main__':
    main()

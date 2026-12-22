"""Post hoc Granite AAAA replay controls. Run from the archive root."""
import argparse
import csv
import json
from pathlib import Path

import llama_cpp as llama
from design import MODELS, ROOT, sha
from run import Decoder

DATA = ROOT / 'granite'
SAMPLE = tuple(range(0, 64, 9))
ARMS = ('solo', 'chunked', 'original', 'clone', 'duplicate')


def require(test, message):
    if not test:
        raise ValueError(message)


def rows(name):
    with (DATA / name).open(encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f))


def control(model, i, record, observed, replay):
    """Use identical token IDs, including the three archived greedy digits."""
    prefix = tuple(map(int, record['tokens'].split()))
    text = record['text'] + 'A='
    require(prefix == model.tok(text, True), f'Prompt tokens differ for {i}')
    digits = ''.join(str(int(observed[i, 'A'*n] > .5)) for n in (1, 2, 3))
    suffixes = [model.tok(d + '\nA=') for d in digits]
    full = model.tok(text + ''.join(d + '\nA=' for d in digits), True)
    require(prefix + sum(suffixes, ()) == full, f'Chunked tokens differ for {i}')
    require(observed[i, 'AAAA'] == float(replay['cached']), f'Cached mismatch for {i}')
    n_vocab = llama.llama_vocab_n_tokens(model.vocab)
    packed_errors = []

    def read(seqs, pos, tokens):
        scores = model.read([(s, pos, tokens) for s in seqs])
        # Decoder.read used the final token's positive index in the batch.
        # The packed output instead has one vocabulary row per requested logit.
        packed = llama.llama_get_logits(model.ctx)
        require(bool(packed), 'Packed logits unavailable')
        for r, seq in enumerate(seqs):
            require(llama.llama_memory_seq_pos_max(model.kv, seq) == pos+len(tokens)-1,
                    f'Incorrect final position on sequence {seq}')
            for j, digit in enumerate((model.zero, model.one)):
                packed_errors.append(abs(float(packed[r*n_vocab + digit]) - scores[r][j]))
        return scores

    start = model.count
    model.clear()
    solo, = read([0], 0, full)
    model.clear()
    single = [read([0], 0, prefix)[0]]
    pos = len(prefix)
    for tokens in suffixes:
        single.append(read([0], pos, tokens)[0])
        pos += len(tokens)

    # Two independent prefills in the same call. The third sequence shares
    # the original prompt by construction. Send all three the same suffix.
    model.clear()
    root, other = read([0, 2], 0, prefix)
    model.clone(0, 1)
    require(llama.llama_memory_seq_pos_max(model.kv, 1) == len(prefix)-1,
            f'Wrong copied prefix length for {i}')
    triple = []
    pos = len(prefix)
    for tokens in suffixes:
        triple.append(read([0, 1, 2], pos, tokens))
        pos += len(tokens)

    out = dict(i=i, path='AAAA', frozen_digits=digits, prefix_tokens=len(prefix),
               total_tokens=len(full), token_positions=model.count-start,
               cached=float(replay['cached']), fresh=float(replay['fresh']))
    for key, (z, o, p) in zip(ARMS, (solo, single[-1], *triple[-1]), strict=True):
        out[key] = p
        out[key+'_zero'], out[key+'_one'] = z, o
    out.update(solo_chunk_gap=abs(out['solo']-out['chunked']),
               chunk_original_gap=abs(out['chunked']-out['original']),
               root_duplicate_gap=abs(root[2]-other[2]),
               clone_max_gap=max(abs(x[0][2]-x[1][2]) for x in triple),
               duplicate_max_gap=max(abs(x[0][2]-x[2][2]) for x in triple),
               clone_max_logit_gap=max(abs(x[0][j]-x[1][j]) for x in triple for j in (0,1)),
               duplicate_max_logit_gap=max(abs(x[0][j]-x[2][j]) for x in triple for j in (0,1)),
               packed_checks=len(packed_errors), packed_max_gap=max(packed_errors))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--weights', type=Path, default=Path('weights'))
    parser.add_argument('--output', type=Path, default=DATA/'controls.csv')
    args = parser.parse_args()
    require(__debug__, 'Run without Python optimization')
    require(not args.output.exists(), f'Use a new --output path. Found {args.output}')
    cfg = json.loads((DATA/'config.json').read_text())
    spec = MODELS['granite']
    require(all(cfg[k] == v for k, v in spec.items()), 'Unexpected Granite checkpoint')
    for field, path in [('inputs', DATA/'inputs.csv'), ('data', DATA/'observations.csv'),
                        ('inference', Path(__file__).with_name('run.py')),
                        ('design', Path(__file__).with_name('design.py'))]:
        require(sha(path) == cfg[field], f'Unexpected digest for {path}')
    weights = args.weights / spec['name']
    require(weights.stat().st_size == spec['size'] and sha(weights) == spec['sha256'],
            'Granite checkpoint does not match models.json')
    inputs = {int(r['i']): r for r in rows('inputs.csv')}
    observed = {(int(r['i']), r['path']): float(r['p']) for r in rows('observations.csv')}
    replay = [r for r in rows('replay.csv') if r['path'] == 'AAAA']
    require(sorted(int(r['i']) for r in replay) == list(SAMPLE), 'Unexpected replay sample')
    model = Decoder(weights, cfg['threads'])
    try:
        require((model.zero, model.one) == (cfg['zero'], cfg['one']), 'Digit tokens differ')
        result = []
        for r in replay:
            i = int(r['i'])
            row = control(model, i, inputs[i], observed, r)
            row['llama_cpp_python'] = llama.__version__
            row['threads'] = cfg['threads']
            result.append(row)
            print(i, *(f'{k}={row[k]:.8f}' for k in ('cached', 'fresh', *ARMS)), flush=True)
    finally:
        model.close()
    with args.output.open('x', encoding='utf-8', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=list(result[0]))
        writer.writeheader()
        writer.writerows(result)
    print('Token positions', sum(r['token_positions'] for r in result))
    print('Packed logit checks', sum(r['packed_checks'] for r in result))
    for key in ('packed_max_gap', 'clone_max_gap', 'duplicate_max_gap', 'solo_chunk_gap',
                'chunk_original_gap', 'clone_max_logit_gap', 'duplicate_max_logit_gap'):
        print(key, max(r[key] for r in result))
    require(all(r['packed_max_gap'] == 0 for r in result), 'Packed reads differ from indexed reads')


if __name__ == '__main__':
    main()

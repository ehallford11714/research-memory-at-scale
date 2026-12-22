"""Fetch the depth experiment's pinned GGUF files or verify them offline."""
import argparse
import hashlib
import json
import os
import re
import stat
import subprocess
import tempfile
from pathlib import Path

MANIFEST = Path(__file__).with_name('models.json')


def check_spec(spec):
    component = r'[A-Za-z0-9][A-Za-z0-9_.-]*'
    if not (re.fullmatch(component + '/' + component, spec['repo'])
            and re.fullmatch(component + r'\.gguf', spec['name'])
            and re.fullmatch(r'[0-9a-f]{40}', spec['revision'])
            and re.fullmatch(r'[0-9a-f]{64}', spec['sha256'])
            and isinstance(spec['size'], int) and spec['size'] > 0):
        raise ValueError(f'Invalid checkpoint record in {MANIFEST}')


def verify(path, spec):
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode):
        raise ValueError(f'Expected a regular file at {path}')
    if info.st_size != spec['size']:
        raise ValueError(f"{path}: {info.st_size} bytes, expected {spec['size']}")
    with path.open('rb') as data:
        digest = hashlib.file_digest(data, 'sha256').hexdigest()
    if digest != spec['sha256']:
        raise ValueError(f"{path}: SHA-256 {digest}, expected {spec['sha256']}")


def fetch(root, spec, verify_only):
    check_spec(spec)
    path = root / spec['name']
    if verify_only or path.exists() or path.is_symlink():
        verify(path, spec)
        return
    root.mkdir(parents=True, exist_ok=True)
    url = ("https://huggingface.co/" + spec['repo'] + "/resolve/"
           + spec['revision'] + "/" + spec['name'])
    print('GET', url, flush=True)
    with tempfile.TemporaryDirectory(dir=root, prefix='.depth-') as staging:
        part = Path(staging) / spec['name']
        subprocess.run(['curl', '--disable', '-fL', '--retry', '3', '--connect-timeout', '30',
                        '--proto', '=https', '--proto-redir', '=https', '--progress-bar',
                        '--output', str(part), url], check=True)
        verify(part, spec)
        # Publish atomically without replacing a concurrently created file.
        # Removing the temporary link leaves the verified destination intact.
        os.link(part, path)


def main():
    specs = json.loads(MANIFEST.read_text(encoding='utf-8'))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--weights', type=Path, default=Path('weights'),
                        help='GGUF directory, default: weights')
    parser.add_argument('--verify-only', action='store_true',
                        help='Require local files without downloading or writing anything')
    parser.add_argument('models', nargs='*', help='Keys to include, default: all (' +
                        ', '.join(specs) + ')')
    args = parser.parse_args()
    keys = list(dict.fromkeys(args.models or specs))
    for key in keys:
        if key not in specs:
            parser.error(f'Unknown model {key!r}. Choose from {", ".join(specs)}')
    try:
        for key in keys:
            spec = specs[key]
            fetch(args.weights, spec, args.verify_only)
            print('PASS', key, spec['name'], spec['size'], spec['sha256'], flush=True)
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        raise SystemExit(f'Checkpoint verification failed. {error}') from error


if __name__ == '__main__':
    main()

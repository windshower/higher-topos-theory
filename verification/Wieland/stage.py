"""Stage the 25 provider library paths in a disposable checkout, without changing HEAD."""
from pathlib import Path
import json, os, subprocess, sys, tempfile

root = Path(__file__).resolve().parent
manifest = json.loads((root / 'providers.json').read_text())

def git(*args, data=None, env=None):
    return subprocess.check_output(['git', *args], input=data, env=env)

def stage():
    if git('rev-parse', 'HEAD').decode().strip() != manifest['base']:
        sys.exit('Expected Book ' + manifest['base'])
    if git('status', '--porcelain'):
        sys.exit('Use a clean disposable checkout at the specified base.')
    with tempfile.TemporaryDirectory(prefix='wieland-index-') as tmp:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(tmp) / 'index'))
        git('read-tree', 'HEAD', env=env)
        offline = root / 'providers.patch'
        if offline.exists() and '--from-git' not in sys.argv:
            git('apply', '--cached', '--whitespace=error', '-', data=offline.read_bytes(), env=env)
        else:
            for item in manifest['providers']:
                patch = git('diff', '--no-ext-diff', '--binary', item['base'], item['sha'],
                            '--', 'HigherToposTheory')
                git('apply', '--cached', '--3way', '--whitespace=error', '-', data=patch, env=env)
        tree = git('write-tree', env=env).decode().strip()
        if tree != manifest['tree_with_provider_sources']:
            sys.exit('Tree mismatch ' + tree)
        paths = git('diff', '--cached', '--name-only', env=env).decode().splitlines()
        expected = [m.replace('.', '/') + '.lean' for m in (root / 'targets.txt').read_text().splitlines()]
        if paths != expected or len(paths) != 25 or not all(p.startswith('HigherToposTheory/') for p in paths):
            sys.exit('Unexpected paths')
        patch = git('diff', '--no-ext-diff', '--cached', '--binary', env=env)
        git('apply', '--index', '--whitespace=error', '-', data=patch)
        if git('write-tree').decode().strip() != tree:
            sys.exit('Checkout mismatch')
        print('Staged', len(paths), 'provider files in', tree)

if __name__ == '__main__':
    stage()

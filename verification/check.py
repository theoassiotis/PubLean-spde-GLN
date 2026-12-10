"""Validate the mathematical source snapshot and its verification interfaces."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import tomllib
from lean_lex import spans, token_hash, self_test

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
if not __debug__:
    raise SystemExit('Run Python without optimization.')

def load(rel):
    return json.loads((ROOT / rel).read_text())

def validate():
    self_test()
    expected = {}
    for line in (ROOT / 'verification/files.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        path = ROOT / name
        assert path.resolve().is_relative_to(ROOT) and not path.is_symlink(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        expected[name] = digest
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*')
              if p.is_file() and not {'.lake', '.git', '__pycache__'} & set(p.relative_to(ROOT).parts)}
    assert actual == set(expected) | {'verification/files.sha256'}, sorted(actual ^ (set(expected) | {'verification/files.sha256'}))
    assert not (ROOT / '.github').exists()
    sources = load('verification/lean-sources.json')
    for rel, info in sources.items():
        assert token_hash((ROOT / rel).read_text()) == info['executable_token_sha256'], rel
    allowed = [item['declaration'] for item in load('verification/statements.json')['statements']]
    for cfgname in ['comparator.json', 'lean4lean.json']:
        cfg = load('comparators/' + cfgname)
        assert cfg['theorem_names'] == allowed and not cfg.get('definition_names')
        assert set(cfg['permitted_axioms']) == ALLOWED_AXIOMS
        assert cfg['challenge_module'] == 'Challenge' and cfg['solution_module'] == 'Solution'
    challenge = (ROOT / 'comparators/Challenge.lean').read_text()
    solution = (ROOT / 'comparators/Solution.lean').read_text()
    for item in load('verification/statements.json')['statements']:
        name = item['declaration'].split('.')[-1]
        for text in [challenge, solution]:
            start = re.search(r'^theorem ' + re.escape(name) + r'\b', text, re.M).start()
            end = text.index(':=\n', start)
            assert token_hash(text[start:end]) == item['signature_token_sha256'], name
    holes = []
    modules = {}
    rootlock = load('lake-manifest.json')
    pins = {p['name']: p['rev'] for p in rootlock['packages'] if p['type'] == 'git'}
    for directory in [ROOT, *(ROOT / 'vendor').iterdir()]:
        cfg = tomllib.loads((directory / 'lakefile.toml').read_text())
        lock = json.loads((directory / 'lake-manifest.json').read_text())
        for package in lock['packages']:
            if package['type'] == 'git':
                assert package['rev'] == pins[package['name']], package
                assert re.fullmatch('[0-9a-f]{40}', package['rev'])
                assert package['url'].split('/')[3] in {'leanprover', 'leanprover-community'}, package
            else:
                path = (directory / package['dir']).resolve()
                assert path.is_relative_to(ROOT) and (path / 'lakefile.toml').is_file(), package
        for req in cfg.get('require', []):
            if 'path' in req:
                path = (directory / req['path']).resolve()
                assert path.is_relative_to(ROOT) and (path / 'lakefile.toml').exists(), req
            else:
                assert req['rev'] == pins[req['name']], req
        for lib in cfg.get('lean_lib', []):
            base = directory / lib.get('srcDir', '.')
            for path in base.rglob('*.lean'):
                if directory == ROOT and path.is_relative_to(ROOT / 'vendor'):
                    continue
                if '.lake' in path.parts:
                    continue
                name = path.relative_to(base).with_suffix('').as_posix().replace('/', '.')
                if name == lib['name'] or name.startswith(lib['name'] + '.') or name in lib.get('roots', []):
                    assert name not in modules or modules[name] == path, name
                    modules[name] = path
    for rel in sources:
        text = (ROOT / rel).read_text()
        for kind, word in spans(text):
            if kind == 'identifier' and word in {'sorry', 'admit', 'axiom'}:
                holes.append((rel, word))
        for line in text.splitlines():
            m = re.match(r'^(?:public )?import\s+(\S+)', line)
            if m:
                name = m[1]
                public = ('Mathlib', 'Lean', 'Init', 'Std', 'Batteries', 'Aesop', 'Qq', 'Plausible', 'ProofWidgets', 'ImportGraph', 'LeanSearchClient', 'Lake', 'Cli')
                assert name in modules or name.startswith(public), (rel, name)
    assert len(holes) == 5 and all(p == 'comparators/Challenge.lean' and w == 'sorry' for p, w in holes), holes
    print(f'PASS inventory and hashes ({len(expected)} files)')
    print(f'PASS executable source contracts ({len(sources)} Lean files)')
    print(f'PASS local dependency paths, public revisions and import closure ({len(modules)} modules)')
    print('PASS five exact statement contracts and isolated challenge placeholders')

def axiom_log(path):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", Path(path).read_text(), re.S)
    needed = {x['declaration'] for x in load('verification/statements.json')['statements']}
    needed |= {'GLNSpde.theorem14_proved', 'GLNSpde.theorem16_proved', 'GLNSpde.proposition18_proved'}
    found = set()
    for name, raw in reports:
        assert {x.strip() for x in raw.split(',') if x.strip()} <= ALLOWED_AXIOMS, (name, raw)
        found.add(name)
    assert needed <= found, needed - found
    print('PASS required transitive axiom reports')

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--axiom-log')
    args = parser.parse_args()
    validate()
    if args.axiom_log:
        axiom_log(args.axiom_log)

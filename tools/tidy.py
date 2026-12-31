#!/usr/bin/env python3
"""tidy.py: unused and repeated declarations out of a copy of a Lean project. The project itself is only read.
  tidy.py setup PROJECT WORK --keep FILE [--keep FILE ...] [--in FOLDER] [--jobs N]
  tidy.py list   WORK [delete|merge]   compiles the copy and says what would go (WORK/state/plan.tsv); changes nothing
  tidy.py delete WORK                  takes out what nothing uses, compiles, puts back what fails
  tidy.py merge  WORK                  of equal declarations one stays, its users are changed, the same way
  tidy.py why    WORK                  what was put back or left, by cause
  tidy.py diff   WORK                  the change as a patch for PROJECT
--keep: a file whose theorems and definitions must stay (your main results). --in: only declarations below this folder are changed."""
import argparse, json, os, pathlib, shutil, subprocess, sys, tomllib
HERE = pathlib.Path(__file__).resolve().parent
KIND = {'delete': 'drop', 'merge': 'dedup'}

def auto():
    if p := os.environ.get('AUTO') or shutil.which('auto'): return p
    p = HERE/'auto/target/release/auto'
    subprocess.run([HERE/'auto/build.sh'], stdout=subprocess.DEVNULL, check=True)
    return str(p)

def setup(a):
    project, work = a.project.resolve(), a.work.resolve()
    if work.exists(): sys.exit(f'{work} exists: name a new folder')
    if work.is_relative_to(project): sys.exit('WORK must be outside the project')
    lakefile = project/'lakefile.toml'
    if not lakefile.exists(): sys.exit('no lakefile.toml: the options of the libraries are read from there (`lake translate-config toml` writes one)')
    libs = sorted({r.split('.')[0] for l in tomllib.loads(lakefile.read_text()).get('lean_lib', []) for r in l.get('roots', [l['name']])})
    for f in a.keep:
        if not (project/f).is_file(): sys.exit(f'--keep {f}: no such file in {project}')
    prefix = subprocess.run(['lean', '--print-prefix'], cwd=project, capture_output=True, text=True, check=True).stdout.strip()
    files = [f for l in libs for f in [project/f'{l}.lean', *(project/l).rglob('*.lean')] if f.is_file()]
    for f in files:
        for d in ('src', 'whole', 'original'):
            to = work/d/f.relative_to(project); to.parent.mkdir(parents=True, exist_ok=True); shutil.copyfile(f, to)
    (work/'whole/Kept.lean').write_text('\n'.join(l for f in a.keep for l in (project/f).read_text().split('\n') if 'import ' not in l))   # with imports it would count as a user of everything
    (work/'files.txt').write_text(''.join(f'{f.relative_to(project)}\n' for f in files))
    (work/'state').mkdir()
    packages = [str(p) for p in sorted(project.glob('.lake/packages/*/.lake/build/lib/lean'))]
    config = {'tree': str(work/'src'), 'src': '.', 'libs': libs, 'direct': {'builder': str(HERE/'builder/build.py'), 'out': str(work/'build'), 'lean': f'{prefix}/bin/lean',
              'packages': packages, 'block': getattr(a, 'in'), 'whole': str(work/'whole'), 'frozen': 'Kept.lean', 'jobs': a.jobs}}
    (work/'state/config.json').write_text(json.dumps(config, indent=1))
    (work/'env.json').write_text(json.dumps({'LEAN': f'{prefix}/bin/lean', 'PROJECTS': str(project), 'LAKEFILE': str(lakefile)}))
    print(f'{len(files)} files of {", ".join(libs)} in {work}')

def run(a, *words):
    env = os.environ | json.loads((a.work/'env.json').read_text())
    return subprocess.run([auto(), *words], env=env).returncode

def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); s = p.add_subparsers(dest='what', required=True)
    c = s.add_parser('setup'); c.add_argument('project', type=pathlib.Path); c.add_argument('work', type=pathlib.Path)
    c.add_argument('--keep', action='append', required=True); c.add_argument('--in', default=''); c.add_argument('--jobs', type=int, default=4)
    for w in ('list', 'delete', 'merge', 'why', 'diff'):
        c = s.add_parser(w); c.add_argument('work', type=pathlib.Path)
        if w == 'list': c.add_argument('kind', nargs='?', choices=list(KIND), default='delete')
    a = p.parse_args()
    if a.what == 'setup': return setup(a)
    a.work = a.work.resolve(); state = str(a.work/'state')
    if a.what == 'list':
        d = json.loads((a.work/'state/config.json').read_text())['direct']
        env = os.environ | json.loads((a.work/'env.json').read_text()) | {'LINT': '1', 'ILEAN': '1'}
        subprocess.run([sys.executable, '-I', d['builder'], a.work/'src', d['out'], a.work/'files.txt', str(d['jobs'])], env=env, check=True)
        code = run(a, 'plan', state, KIND[a.kind]); plan = a.work/'state/plan.tsv'
        if not code and plan.exists(): print(f'the list: {plan}'); print(plan.read_text()[:4000], end='')
        return code
    if a.what in KIND: return run(a, 'run', state, KIND[a.what])
    if a.what == 'why': return run(a, 'why', state)
    r = subprocess.run(['git', 'diff', '--no-index', '--no-prefix', 'original', 'src'], cwd=a.work, capture_output=True, text=True).stdout
    head = lambda l: l.startswith(('diff --git original/', '--- original/', '+++ src/'))
    print(''.join(l.replace(' original/', ' a/', 1).replace(' src/', ' b/', 1) if head(l) else l for l in r.splitlines(True)), end='')

if __name__ == '__main__': sys.exit(main())

"""Compiles Lean files with `lean` itself (no Lake: no C files), each in a sandbox without network, imports first.
Usage: python3 -I build.py SRC OUT LIST [JOBS]    SRC: tree with the files; OUT: gets lib/*.olean, log/, times.tsv; LIST: one path per line.
A file is skipped (outcome `needs`) when a file it imports from LIST failed. LEAN: the compiler (default: `lean` on PATH). PROJECTS: Lake projects whose compiled files and packages are used, separated by `:`. LAKEFILE: where the options of the libraries stand (default SRC/lakefile.toml). HIDE: folders that what is compiled must not read, separated by `:` (default: .ssh, .gnupg, .aws, .claude in the home folder). EXTRA: more options for lean; LINT=1: linters on everywhere; MORE_LIB: further folders with compiled files. ILEAN=1: also OUT/ilean/*.ilean (where each name of the text points); a file without one counts as not compiled. OLD=1: compile only files whose own text has no compile without errors yet, each against the last compiled file of what it imports, also if that failed now: most errors come out in one round; outcome `old` where a normal call must still look. STOP=1, with OLD=1: nothing above a file that failed (outcome `needs`). TRACE=1: messages as JSON, with the `simp only` form of every simp call (for only.py).
Files already compiled in OUT from the same text are kept, also when only proofs of theorems changed in the files they import (`face`). First comes the file with the longest chain of compile time above it.
Names: a new OUT is compiled with module names (`--root`; mark: OUT/lib/.named). An OUT from before that has the path of SRC in its private names; it goes on in that old way until it is made anew, never both in one folder.
STORE: folder that all builds share (off unless set; the folder must exist): compiled files found by text, imports down to the last one, options and compiler, as hard links, and the times of all files. Only for an OUT with module names. Clean up: find STORE -name olean -links 1 -mtime +7 -printf '%h\\n' | xargs -r rm -rf   (what no folder uses any more).
OLD=1: an older compile counts (outcome `old`) while something below it is not in order. OLD=try: for a search about one file: it counts always.
OWED=DIR: off unless set. DIR has the texts of the last green state (STATE/before of a run). What names nothing that changed since then (owed.py) is not compiled but listed in OUT/owed.txt; what is compiled on top of such a file gets the outcome `old`, not `ok`.
SHARED: files are compiled, proofs included, in one process that has Mathlib loaded once (`worker`); what it cannot take and every file with an error is compiled alone by `lean`, so a failure has the normal messages. SHARED=0: off. Off by itself with fewer than 3 files to compile, with EXTRA or TRACE, without Mathlib in PROJECTS and in an old folder. SHARED_MB (12000): above that much memory of its own a process takes no more files and a new one starts. The log of a file compiled that way ends with a line `SHARED`; its row in times.tsv has its share of the processor time and the memory of the whole process.
NOW: OUT/now.json says at least every 20 s what is open, what fails, how much waits behind it, and what is left (read by `auto state` and `auto watch`).
FIRST=FILE (one path per line): these files come first, each with all it imports, in the order of the lines; the rest by the longest chain. No result and no key depends on it.
EARLY=1: stops before the end when a file that fails keeps so much waiting that mending it now is quicker by the clock; ASIDE: files (one per line) that are known to fail and do not count for that.
ASKED=1, with ILEAN=1: every compile also writes OUT/ilean/MODULE.asked: the names of imported gln files Lean asked for, an empty line, the namespaces; a file with an error MODULE.asked-red; and MODULE.asks, every question whatever the answer (asked.c). No key knows of it.
REUSE=1, with ASKED=1, REUSE_FROM=an older OUT, REUSE_SRC=its text: before every compile `reuse` (tool/reuse) says from the notes of REUSE_FROM whether the old result would come out again; the file is compiled all the same and the two results are compared. One line per file, only appended, in OUT/reuse.tsv: file, said (same|compile), result (same|other|error|skipped), reasons, parts that differ. An old result counts only if LOG/MODULE.below shows that it and all below it are of one text, with these options. REUSE_MB (3000): memory after which `reuse` is started again.
REUSE=skip: what is `same` is linked and not compiled. Refused unless REUSE_RECORD (such reuse.tsv files, `:` between) has REUSE_MIN (1000) lines `same` with a result, none of them wrong, all made with the present tools (reuse.tsv.with). One in REUSE_PROBE (50) is compiled all the same; the first wrong one ends the skipping.
With ASYNC=0 a file whose try alone fails at a limit (heartbeats, depth of recursion) is tried once more without `Elab.async=false`, before it counts as failed or its heads are made. Right: it counts, with the same key; its stamp says `async=1`, alone.tsv and build.log tell it. It gets no .beats and no .cmds (they need one thread), so beats.none names it.
BEATS=1, with ASKED=1 and ASYNC=0: also OUT/ilean/MODULE.beats, a line per command: line, kind, name, heartbeats, limit, smallest limit inside, ms (asked.c); hot.sh lists the files near a limit. CMDS=1, with ASKED=1, not with MEMO (a remembered answer hides questions): MODULE.cmds, which of its questions each command asked. No key and no stamp knows of either; a result from before has none: the start says how many, the end how many files have none in all; OUT/beats.none lists them.
INDEX=1, with ILEAN=1: a file compiled in the shared process also gets OUT/ilean/MODULE.used: line, kind, names (s used by simp, t tried by it, i instances tried, u unfolded, k unfolded by the kernel, x could not be unfolded, n notations and macros). No key knows of it; a file compiled alone or from the store may have none. INDEX=2: a file of the store without that record is not taken, it is compiled.
LOW_GB (10): no new compile starts while less memory is available, except when nothing runs; then the shared process, if it holds more than 3 GB, takes no more files either, so that its memory comes back. Files known to need over BIG_MB (8000) never run two at once. TIMES: further tables like times.tsv for that and for the order (times_all.py). DISK_GB (20): under that much free disk nothing new starts, neither files nor heads nor second tries; the run waits, says so, and goes on when there is room. OUT/build.log: a line every PULSE (600) seconds and when it holds back. TIMEOUT (1800): seconds by the clock for one file.
STILL (300; 0: off): if files are open and for so many seconds none ends, none starts and no process of the compiles uses processor time, the shared processes among them are ended and their files compiled alone; if nothing moves after that either, the builder says so and ends with 2. With no file open it only says that it waits.
OUT/options.tsv: every set of options that was passed, with a number; OUT/options.of.tsv: file, number, by `worker` or `lean`. A start is refused when they are not those of the lakefile. OUT/state.tsv: file, ms for the state its imports give, MB of the shared process.
OUT/alone.tsv: file, why it left the shared process, and for `error` its first three errors there: `lean` alone may be content with the file, then the log has nothing.
A file for which `lean` loads something before `import Mathlib` gets its modules, so its instances, in another order than the shared process has them: it goes to `lean` alone (OUT/alone.tsv: `another order`).
MEMO_STOP=N (1): the run stops at the N-th remembered answer that differs. With N over 1 a file with one before that is listed (OUT/memo.odd.tsv), its result thrown away and the file compiled alone, without the memory.
HEADS=1: a file that fails does not stop what stands above it: its heads (statements and definitions, every proof of a theorem as `sorry`: debug.proofAsSorry) are compiled into OUT/heads/lib, and what stands above is compiled whole on top of them, there too, so one run shows all faults. Outcome `rests`: green, but on heads. It is no result: not in OUT/lib, not in STORE, no key, compiled again by the next run. The last line says NOT GREEN and how many rest on heads, and the exit code is 1 unless every file is `ok`. If the heads fail too (a statement is broken), what stands above stays `needs`. OUT/heads/heads.tsv: file, what (heads | rests | kept: finished before the fault | red: fails above heads | broken: the heads fail), processor seconds, numbers of the failed files it rests on, key, its own number if it failed.
The run after that (with or without HEADS) keeps the last heads in OUT/heads.was. When a file that had heads is well, it says whether it shows what its heads showed (needs `reuse`), so whether what was green on them had the same input; it is compiled again all the same. OUT/heads.again.tsv: file, before, now, how the files below it compare; `HEADS WRONG` when green on heads became an error though nothing else changed.
Exit code, the same for every caller: 0 = every file is `ok` (OWED: or owed); 1 = it came to its end and looked at every file, but not every one is `ok` (failed, above a failure, on heads, `old`); any other number = it broke off and says nothing about what it did not reach (2: refused, stopped early, stopped by a watch, or a fault in here). The last line of stdout, `.. compiled now ..`, comes only with 0 and 1, or with the word STOPPED EARLY.
WATCHED=S (off): the run stops when a file has failed for S seconds and OUT/watched.json does not name it, i.e. `auto watch` has not told it and been started again since. For short runs with somebody there: at night it gives up good work.
LIST must be closed under imports: a start is refused when a file imports one of SRC that is neither in LIST nor compiled (OUT/not-in-list.txt); with OLD it is only said.
Settings for speed, all off by default; together they are the FORM of a run: LEAN = a compiler that is not in official.tsv (a patched one); ASYNC=0: `Elab.async=false`; MEMO=1: the shared process remembers instance searches (Memo.lean; MEMO=2 only counts), MEMO_WATCH=N: every N-th remembered answer is searched again (further MEMO_* of Memo.lean count, too). The form is part of every key, of the place in STORE, of the notes and of the stamp, so results and notes of two forms never stand for each other. A start is refused in an OUT, or with a MORE_LIB, of another form. If the shared process says `memo: watch` with anything but `0 different`, the run stops at once (exit 2). What was made with that memory is then in doubt: memo.wrong in OUT and STORE, and with it no start with MEMO there.
MIMALLOC_* (MIMALLOC_PURGE_DELAY=-1: freed memory is kept) changes no byte of a result: it stands in the stamp and in the START line, in no key.
Stamps: OUT/log/MODULE.by says for every result what made it: the texts it was made from (down to the last import) and size and time of the .olean, then one line for its own maker and one for each other maker below it: compiler, packages (by content), `lean` or worker, INDEX, recorder, other settings. What another worker, recorder or INDEX made is used all the same; one line at the start says how many. What another compiler made is not, except one that is official as well. Another Mathlib is refused (OUT/packages). The sums are kept in SUMS (default sums.tsv beside this file).
OFFICIAL=1 (or a file; default official.tsv beside this file; its lines: `compiler SUM`, `packages SUM`, and `worker SUM` only if files of the shared process shall count): the last run. A finished or stored file counts only if its stamp says: made from exactly these texts, by the official compiler with the official packages and plain settings, on top of only such files. All others, also those without a stamp, are made again, each by `lean` alone. Refused with another compiler or Mathlib and with any switch that skips, adds or borrows. The last line says OFFICIAL GREEN or NOT GREEN, exit 1 if not. OFFICIAL=show: prints the two sums of now and ends.
DRY=1: only says what is finished, what would be compiled and why, and ends; writes only OUT/start.tsv, OUT/lock and empty folders. With SRC = a planned text: what the change would cost now ("wait" or "go").
MISSING_MAX: a start is refused when more files than this are neither compiled in OUT nor in the store; they are listed in OUT/missing.txt.
After a power cut, a restart of the machine or a sync that failed (boot_id; OUT/synced, STORE/synced): every result is read once and compared with its sum (log/MODULE.sum: key, and SHA-256 of every part); what does not fit is compiled again. A result from before the sums counts if it was there at the last sync (every PULSE seconds). Proved in proof/Cut.lean, tried by traps-cut.py. A file that ends without any message (killed) is tried once more."""
import ast,atexit,ctypes,fcntl,sys,os,re,json,shutil,runpy,tomllib,subprocess,threading,queue,time,hashlib,pathlib,heapq,collections
END=[2]   # the exit code. Python ends with 1 after an error in here and after sys.exit('text'); 1 has another meaning, so only the places that know better change this
@atexit.register
def ended():
    if END[0]:
        try: sys.stdout.flush(); sys.stderr.flush()
        finally: os._exit(END[0])
SRC,OUT=(pathlib.Path(x).resolve() for x in sys.argv[1:3]); J=int(sys.argv[4]) if len(sys.argv)>4 else 9
files=[l.strip() for l in open(sys.argv[3]) if l.strip()]; mod=lambda f:f[:-5].replace('/','.'); F={mod(f):f for f in files}
libs=tomllib.load(open(os.environ.get('LAKEFILE') or SRC/'lakefile.toml','rb')).get('lean_lib',[]); root={r:l for l in libs for r in l.get('roots',[l['name']])}
able={}   # which libraries name this file or folder in `globs` (all of gln's are plain names)
for i,l in enumerate(libs):
    for x in l.get('globs',l.get('roots',[l['name']])): able.setdefault(x,[]).append(i)
ASYNC=os.environ.get('ASYNC')!='0'; WATCH=0
if not re.fullmatch('[1-9][0-9]*',MSTOP:=os.environ.get('MEMO_STOP') or '1'): sys.exit('START REFUSED: MEMO_STOP is a number from 1 on')
MSTOP=int(MSTOP)   # in no key: a result with a different answer is thrown away, whatever the number
if os.environ.get('ASYNC','') not in('','0','1'): sys.exit('START REFUSED: ASYNC is 0 or 1')
MEMO=sorted((k,v) for k,v in os.environ.items() if (k=='MEMO' or k.startswith('MEMO_')) and k!='MEMO_STOP' and v and (k,v) not in(('MEMO','0'),('MEMO_WATCH','0')))
if MEMO:
    if MEMO[0][0]!='MEMO': sys.exit(f'START REFUSED: {MEMO[0][0]} without MEMO')
    if (k:=[k for k,v in MEMO if k in('MEMO','MEMO_WATCH') and not re.fullmatch('[1-9][0-9]*',v)] or [k for k,v in MEMO if re.search(r'[\s,]',v)]): sys.exit(f'START REFUSED: {k[0]} has a value the worker would not understand')
    WATCH=int(dict(MEMO).get('MEMO_WATCH',0))
LIMIT=('-DmaxHeartbeats=','-DsynthInstance.max','-Dlinter.','--tstack=')
def facing(m):   # the options that count for the files above: limits and linters change no result, so with only these other than by the old rule, what stands above stays compiled
    a,b=flags(m),flags(m,True); return b if [x for x in a if not x.startswith(LIMIT)]==[x for x in b if not x.startswith(LIMIT)] else a
EXTRA=os.environ.get('EXTRA','').split()+(['--json','-Dtactic.simp.trace=true'] if os.environ.get('TRACE') else [])
ILEAN=bool(os.environ.get('ILEAN')); OLD=bool(os.environ.get('OLD')); ONLY=os.environ.get('OLD')=='try'; STOP=bool(os.environ.get('STOP')); OWED=os.environ.get('OWED'); LINT=bool(os.environ.get('LINT'))   # LINT=1: leave out the lakefile's `linter.all=false`, so that such files give warnings too
def flags(m,old=False): return [x for x in flags0(m,old) if not(LINT and x.startswith('-D') and x.endswith('linter.all=false'))]+([] if ASYNC else ['-DElab.async=false'])+EXTRA
def lakecheck(files):   # the lakefile read once more, not through flags0: what a library names and what `flags` passes must be the same
    top=tomllib.load(open(os.environ.get('LAKEFILE') or SRC/'lakefile.toml','rb')); keys=('leanOptions','moreLeanArgs','weakLeanArgs','moreGlobalServerArgs','platformIndependent','precompileModules','plugins','dynlibs'); bad=[]
    if j:=[x for x in top.get('weakLeanArgs',[]) if re.fullmatch('-j[0-9]+',x)]: top['weakLeanArgs']=[x for x in top['weakLeanArgs'] if x not in j]; print(f'{" ".join(j)} of the whole package is left out: only a number of threads',file=sys.stderr)
    bad+=[f'{k} of the whole package' for k in keys if top.get(k)]+[f'{k} of {l["name"]}' for l in top.get('lean_lib',[]) for k in keys if l.get(k) and k not in('leanOptions','weakLeanArgs')]
    sets={(): 'none'}
    for l in top.get('lean_lib',[]):
        x=[f"-D{o['name']}={json.dumps(o['value']) if not isinstance(o['value'],str) else o['value']}" for o in l.get('leanOptions',[])]+l.get('weakLeanArgs',[]); sets[tuple(sorted(y for y in x if not(LINT and y.startswith('-D') and y.endswith('linter.all=false'))))]=l['name']
    own=['-DElab.async=false']*(not ASYNC)+EXTRA; seen={}
    for m in files: seen.setdefault(tuple(flags(m)),m)
    for x,m in seen.items():
        y=list(x)
        for o in own:
            if o in y: y.reverse(); y.remove(o); y.reverse()
            else: bad.append(f'{o} is not passed to {F[m]}')
        mine_=[l for l in top.get('lean_lib',[]) if any(m==r or m.startswith(r+'.') for r in l.get('roots',[l['name']]))]
        if tuple(sorted(y)) not in sets or not y and not LINT and mine_ and all(l.get('leanOptions') or l.get('weakLeanArgs') for l in mine_): bad.append(f'{F[m]} gets {" ".join(y) or "nothing"}, which no library names')
    if LINT: print('LINT=1: linter.all=false of the lakefile is left out',file=sys.stderr)
    if bad: sys.exit('START REFUSED: the options are not those of the lakefile: '+'; '.join(bad[:5]))
def flags0(m,old=False):   # Lake's rule (Package.findModule?): the last library that can build the module; `globs` name single files with their own options. old: the rule until 31 Dec 2026
    p=m.split('.'); pre=['.'.join(p[:i]) for i in range(len(p),0,-1)]
    for l in ([root[x] for x in pre if x in root] if old else [libs[i] for i in sorted({i for x in pre for i in able.get(x,()) if x==m or x in libs[i].get('roots',[libs[i]['name']])},reverse=True)]):
        if l:
            v=lambda x:str(x).lower() if isinstance(x,bool) else str(x)
            return [f"-D{o['name']}={v(o['value'])}" for o in l.get('leanOptions',[])]+list(l.get('weakLeanArgs',[]))
    return []
V=os.environ.get('LEANV','434'); PK=[pathlib.Path(x) for x in os.environ.get('PROJECTS','').split(':') if x]; MATHLIB=[p for q in PK for d in ('','.lake/packages/mathlib/') if (p:=q/d/'.lake/build/lib/lean/Mathlib.olean').exists()]   # V is only a word in the key of STORE
LEAN=os.environ.get('LEAN') or shutil.which('lean') or sys.exit('no lean: set LEAN')
HIDE=[x for d in (os.environ.get('HIDE') or ':'.join(os.path.expanduser('~/'+d) for d in ('.ssh','.gnupg','.aws','.claude'))).split(':') if os.path.isdir(d) for x in ('--tmpfs',d)]
path=':'.join([str(OUT/'lib')]+os.environ.get('MORE_LIB','').split()+[str(p) for q in PK for p in [*q.glob('.lake/build/lib/lean'),*q.glob('.lake/packages/*/.lake/build/lib/lean')]])
W="import sys,resource as r,subprocess as s;c=s.call(sys.argv[1:]);u=r.getrusage(r.RUSAGE_CHILDREN);print('USAGE',round(u.ru_utime+u.ru_stime,1),u.ru_maxrss//1024,flush=True);sys.exit(c)"
def solid(p,t):   # all of the new text or all of the old one, also after a power cut
    with open(q:=pathlib.Path(f'{p}.{os.getpid()}.new'),'w') as h: h.write(t); h.flush(); os.fsync(h.fileno())
    os.replace(q,p)
    f=os.open(q.parent,os.O_RDONLY); os.fsync(f); os.close(f)
OFF=os.environ.get('OFFICIAL') or ''; OFF='' if OFF=='0' else OFF; HERE=pathlib.Path(__file__).resolve().parent; SUMS=pathlib.Path(os.environ.get('SUMS') or HERE/'sums.tsv')
SET=sorted((k,v) for k,v in os.environ.items() if v and (k in('LD_PRELOAD','LD_LIBRARY_PATH') or k.startswith('LEAN_') and k not in('LEAN_PATH','LEAN_NUM_THREADS','LEAN_CC')))   # what else of the environment reaches `lean`
MALLOC=sorted((k,v) for k,v in os.environ.items() if v and k.startswith('MIMALLOC_'))   # no byte of a result depends on it
if OFF not in('','show') and (k:=[k for k in('ASKED','INDEX','REUSE','HEADS','OLD','OWED','EXTRA','TRACE','LINT','MORE_LIB') if os.environ.get(k,'') not in('','0')]+[k for k,_ in [*SET,*MEMO,*MALLOC]]+['ASYNC']*(not ASYNC)): sys.exit('START REFUSED: OFFICIAL goes with none of '+' '.join(k))
known=dict(x for l in SUMS.open(errors='replace') if len(x:=l.rstrip('\n').rsplit('\t',1))==2 and re.fullmatch('[0-9a-f]{64}',x[1])) if SUMS.exists() and not OFF else {}; many=len(known)   # OFFICIAL reads everything itself
def filesum(p):
    x=os.stat(p); k=f'{p}\t{x.st_size}\t{x.st_mtime_ns}\t{x.st_ctime_ns}'
    if k not in known:
        with open(p,'rb') as h: known[k]=hashlib.file_digest(h,'sha256').hexdigest()
    return known[k]
def foldersum(h,d):   # by content and place in the folder: a copy elsewhere is the same
    for a,ds,fs in os.walk(d,followlinks=True):
        ds.sort()
        for f in sorted(fs):
            if '.olean' in f or '.so' in f or f.endswith('.ir'): h.update(f'{os.path.relpath(a+"/"+f,d)} {filesum(a+"/"+f)}\n'.encode())
def sums():   # compiler, packages
    try: top=subprocess.run([LEAN,'--print-prefix'],text=True,capture_output=True,cwd='/',timeout=60).stdout.strip()
    except (OSError,subprocess.TimeoutExpired): top=''
    top=pathlib.Path(top if top and os.path.isdir(top) else pathlib.Path(shutil.which(LEAN) or LEAN).resolve().parent.parent); c,q=hashlib.sha256(),hashlib.sha256()
    for x in dict.fromkeys([os.path.realpath(shutil.which(LEAN) or LEAN),os.path.realpath(top/'bin/lean')]): os.path.exists(x) and c.update(filesum(x).encode())
    foldersum(c,top/'lib'); more=os.environ.get('MORE_LIB','').split()
    for d in path.split(':')[1+len(more):]: q.update(b'folder\n'); foldersum(q,d)
    return c.hexdigest()[:16],q.hexdigest()[:16]
COMP,PACK=sums(); WORK,REC=(filesum(HERE/x)[:16] if (HERE/x).exists() else '-' for x in('worker','asked.so'))
if len(known)>many:
    try: (n_:=SUMS.with_name(f'{SUMS.name}.{os.getpid()}')).write_text(''.join(f'{k}\t{v}\n' for k,v in known.items())); n_.replace(SUMS)
    except OSError: pass
if OFF=='show': END[0]=0; sys.exit(print(f'compiler\t{COMP}\npackages\t{PACK}') or 0)
PIN=collections.defaultdict(set)
for l in (q.open() if (q:=HERE/'official.tsv' if OFF in('','1') else pathlib.Path(OFF)).exists() else ()):
    if len(x:=l.split())>1: PIN[x[0]].add(x[1])
if OFF:
    if COMP not in PIN['compiler']: sys.exit(f'START REFUSED: {LEAN} is not the official compiler: its sum is {COMP}, {q} has {" ".join(PIN["compiler"]) or "none"}')
    if PACK not in PIN['packages']: sys.exit(f'START REFUSED: the compiled packages are not the official ones: their sum is {PACK}, {q} has {" ".join(PIN["packages"]) or "none"}')
FORM=','.join([f'lean={COMP}']*(COMP not in PIN['compiler'])+['async=0']*(not ASYNC)+[f'{k.lower()}={v}' for k,v in MEMO]); FKEY=f' form={FORM}'.encode() if FORM else b''   # plain: nothing, so the keys of before stay
maker=lambda w: f"compiler={COMP} packages={PACK} by={'worker:'+WORK if w else 'lean'} index={int(bool(w) and os.environ.get('INDEX','0') not in('','0'))} recorder={REC if os.environ.get('ASKED')=='1' and ILEAN and V=='434' else '-'} set={hashlib.sha256(repr(SET).encode()).hexdigest()[:8] if SET else '-'}"+(f' form={FORM}' if FORM else '')+(' mimalloc='+','.join('_'.join(f'{k[9:].lower()}:{v}'.split()) for k,v in MALLOC) if MALLOC else '')
def formof(x):   # of a line of a stamp; one from before the forms names only its compiler
    x=dict(y.split('=',1) for y in x.split() if '=' in y); return x.get('form') or ('' if x.get('compiler') is None or x['compiler'] in PIN['compiler'] else 'lean='+x['compiler'])
GOODMAKER={f'compiler={c} packages={q} by={b} index=0 recorder=- set=-' for c in PIN['compiler'] for q in PIN['packages'] for b in('lean',*('worker:'+w for w in PIN['worker']))}
for d in('lib','log','ilean'): (OUT/d).mkdir(parents=True,exist_ok=True)
lakecheck(F)
DRY=os.environ.get('DRY')=='1'; LOCK=open(OUT/'lock','a')   # free again when this process ends, however it ends
try: DRY or fcntl.lockf(LOCK,fcntl.LOCK_EX|fcntl.LOCK_NB)
except OSError: sys.exit(f'another builder works in {OUT}: two at once can leave a false note (survivor_breaks in Big.lean)')
MARK=OUT/'lib/.named'
if not MARK.exists() and next((OUT/'lib').rglob('*.olean'),None) is None: MARK.touch()
NAMED=MARK.exists(); STORE=pathlib.Path(os.environ.get('STORE','')) if NAMED and os.environ.get('STORE') else None
if STORE and not STORE.is_dir(): STORE=None
for x in os.environ.get('MORE_LIB','').split():
    if (pathlib.Path(x)/'.named').exists()!=NAMED: sys.exit(f'{x} and {OUT}: one has module names, the other has not. Make the older one anew.')
if OFF and not NAMED: sys.exit('START REFUSED: OFFICIAL needs a folder with module names')
if (x:=OUT/'packages').exists() and x.read_text()!=PACK and next((OUT/'log').glob('*.key'),None): sys.exit(f'START REFUSED: {OUT} was compiled with ANOTHER MATHLIB (or package): sum {x.read_text()}, now {PACK}. Its results do not fit; take a new OUT. (If only files changed that nothing imports: put {x} aside.)')
if not DRY: solid(OUT/'packages',PACK)
if not NAMED: print('old folder without module names, goes on that way: '+str(OUT),file=sys.stderr)
dep={}; txt={}; imp={}
for m,f in F.items():
    b=(SRC/f).read_bytes(); txt[m]=b
    imp[m]=re.findall(r'^(?:public )?(?:meta )?import (?:all )?(\S+)',b.decode(),re.M); dep[m]=[x for x in imp[m] if x in F]
def there(x,seen={}):   # as Lean looks: only the first folder of LEAN_PATH that has the first part of the name counts
    if x not in seen:
        p=x.split('.')[0]; tops.update(y.split('.')[0] for y in F) if not tops else None
        d=next((d for d in path.split(':') if d==str(OUT/'lib') and p in tops or os.path.isdir(d+'/'+p) or os.path.exists(d+'/'+p+'.olean')),None); seen[x]=bool(d) and os.path.exists(d+'/'+x.replace('.','/')+'.olean')
    return seen[x]
tops=set(); lost_=[(m,x) for m in F for x in imp[m] if x not in F and not there(x)]; gap=[(m,x) for m,x in lost_ if (SRC/(x.replace('.','/')+'.lean')).exists()]
if gap:
    k=list(dict.fromkeys(x.replace('.','/')+'.lean' for _,x in gap)); x=f'LIST is not closed under imports: {k[0]} is imported by {F[gap[0][0]]}, but is neither in LIST nor compiled; {len(k)} such files'
    if not DRY: (OUT/'not-in-list.txt').write_text(''.join(f+'\n' for f in k))
    if not OLD: sys.exit(f'START REFUSED: {x}'+('' if DRY else f', all in {OUT}/not-in-list.txt'))
    print(x,file=sys.stderr,flush=True)
if (k:=[(m,x) for m,x in lost_ if not (SRC/(x.replace('.','/')+'.lean')).exists() and any('.'.join(x.split('.')[:i]) in root for i in range(1,x.count('.')+2))]): print(f'!! {len(k)} imports name no file of the text, the first: {k[0][1]} in {F[k[0][0]]}',file=sys.stderr,flush=True)
rev=collections.defaultdict(list); n={m:len(set(d)) for m,d in dep.items()}
for m,d in dep.items():
    for x in set(d): rev[x].append(m)
THM=re.compile(r'(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|nonrec)\s+)*(?:theorem|lemma)\s'); TOP=re.compile(r'^(?=[@a-z#/\[])',re.M); LET=re.compile(r'\b(let|have|letI|haveI|suffices|show)\b')
def face(t):   # the text without the proofs of its theorems: what the users of a file can see. In doubt the proof stays in.
    out=[]; t=re.sub(r'\A/-(?![-!]).*?-/\n','',t,flags=re.S)   # a header comment (copyright) is nothing its users see
    for b in TOP.split(t):
        if THM.match(b):
            d=0
            for j,c in enumerate(b):
                if c in '([{⟨⦃': d+=1
                elif c in ')]}⟩⦄': d-=1
                elif c==':' and d==0 and b[j+1:j+2]=='=': b=b if LET.search(b[:j]) else b[:j]+':= proof\n'+('sorry' if re.search(r'\b(sorry|admit)\b',b[j:]) else ''); break
        out.append(b)
    return ''.join(out)
okey={}; fo={}; fkey={}; key={}; mine={}; full={}; run={}; state={}; t0=time.time(); H=lambda *a: hashlib.sha256(b''.join(a)).digest(); L=lambda m,e: OUT/'log'/(m+e)
order=[m for m in F if n[m]==0]; left=dict(n); lead_={}
def lead(x):   # the first file `lean` has loaded for x, and whether all of Mathlib is below x
    if x not in lead_:
        t=txt.get(x) or (get(SRC/(x.replace('.','/')+'.lean')) if x!='Mathlib' and not x.startswith('Mathlib.') else b''); a=imp[x] if x in imp else re.findall(r'^(?:public )?(?:meta )?import (?:all )?(\S+)',t.decode(),re.M)
        lead_[x]=(lead(a[0])[0] if a else x,x=='Mathlib' or any([lead(y)[1] for y in a]))
    return lead_[x]
def turned(m): a,b=lead(m); return b and a!='Mathlib' and not re.search(rb'^module\s*$',txt[m],re.M)   # `lean` loads something before `import Mathlib`: another order of instances than in the shared process, which refuses such a file (Worker.lean, `sameOrder`: exact; this here takes in a few more). Until 31 Dec 2026 it did not: so these files have keys of their own. What stands on them keeps its key: `ff` without it
get=lambda p: p.read_bytes() if p.exists() else b''
for m in order:   # imports first; the keys of all files
    fl,ff=(' '.join(f(m)).encode()+FKEY for f in(flags,facing)); fl+=b' order'*turned(m); ds=sorted(set(dep[m])); fd=b''.join(fkey[x] for x in ds)
    key[m]=H(b'3' if NAMED else b'2',txt[m],fl,fd); fkey[m]=H(face(txt[m].decode()).encode(),ff,fd); below=b''.join(fo[x] for x in ds); okey[m]=H(txt[m],fl,below); fo[m]=H(txt[m],ff,below); mine[m]=H(b'own3' if NAMED else b'own',txt[m],fl)
    for y in rev[m]:
        left[y]-=1
        if left[y]==0: order.append(y)
E=os.environ.get; LOW=float(E('LOW_GB') or 10); DISK=float(E('DISK_GB') or 20); BIG=int(E('BIG_MB') or 8000); PULSE=float(E('PULSE') or 600); TIMEOUT=int(E('TIMEOUT') or 1800); STILL=float(E('STILL') or 300)
BOOT=E('BOOT_ID') or open('/proc/sys/kernel/random/boot_id').read().strip()   # BOOT_ID: for the test
def note(s):
    with open(OUT/'build.log','a') as h: h.write(time.strftime('%d.%m. %H:%M:%S ',time.gmtime())+s+'\n')
def mend(p):   # a table that only grows, after a power cut: no half line, no zeros; else the next line is glued to it
    b=get(p); g=b''.join(l for l in b.splitlines(True) if l.endswith(b'\n') and b'\0' not in l)
    if g!=b: solid(p,g.decode(errors='replace')); note(f'{p.name}: {len(b)-len(g)} bytes of torn lines taken away')
if not DRY:
    for x in ('times.tsv','did.tsv','state.tsv','alone.tsv','options.tsv','options.of.tsv','memo.odd.tsv','reuse.tsv','heads.again.tsv'): mend(OUT/x)
    if STORE: mend(STORE/'times.tsv')
SYNC=[(d,os.open(d,os.O_RDONLY)) for d in filter(None,(OUT,STORE))]   # open from the start: Linux tells an error of the disk to all who had it open before, to a later one only if nobody has heard it yet
def unmark():   # after a failed sync what is read may be in memory only, also what lies in the store. As after a restart of the machine: the next start looks at everything, and what has no sum counts only if it is older than the last good sync
    for d,_ in SYNC:
        p=d/'synced'; x=mark(d)
        try: solid(p,f'failed {x[1]}') if x else p.unlink(missing_ok=True)
        except OSError:
            try: os.truncate(p,0)   # needs no room
            except OSError: pass
def synced():   # everything written before `t` is on disk; only then the marks say so
    t=time.time(); os.sync()
    for d,f in SYNC:   # os.sync() never says that writing failed (full or broken disk), syncfs does
        if ctypes.CDLL(None,use_errno=True).syncfs(f): x=f'SYNC FAILED in {d}: {os.strerror(ctypes.get_errno())}; stopped. What was made since the last sync may not be on disk; the next start looks at every result'; unmark(); print(x,file=sys.stderr,flush=True); note(x); os._exit(2)
    for d in filter(None,(OUT,STORE)): solid(d/'synced',f'{BOOT} {t}')
def sumof(p,disk=False):   # disk: what the disk has, not what is still in memory. Only asked for: a page that waits to be written or that a program has mapped stays, and nobody asks the disk's own memory
    with open(p,'rb') as h:
        if disk: os.posix_fadvise(h.fileno(),0,0,os.POSIX_FADV_DONTNEED)
        return hashlib.file_digest(h,'sha256').hexdigest()
NOTES=('used','asked','asks','beats','cmds')   # what may lie beside MODULE.ilean and goes with it, into the store and out of it
def outparts(m): o=OUT/'lib'/(m.replace('.','/')+'.olean'); return {**{'olean'+e:pathlib.Path(str(o)+e) for e in('','.server','.private')},**{e:OUT/'ilean'/(m+'.'+e) for e in('ilean',*NOTES)}}
def beaten(p):   # is this record of heartbeats whole: its last row is the end of the file (or `#exit`); a cut one counts as none
    try:
        with open(p,'rb') as h: h.seek(max(0,os.fstat(h.fileno()).st_size-400)); x=h.read().split(b'\n')
    except OSError: return False
    return len(x)>1 and not x[-1] and x[-2].split(b'\t')[1:2] in([b'eoi'],[b'exit'])
def tailed(p):   # `lean -i` ends with 0 on a full disk too and leaves the beginning of the file; the version comes last in it
    try:
        with open(p,'rb') as h: h.seek(max(0,os.fstat(h.fileno()).st_size-40)); return bool(re.search(rb'"version":\d+}$',h.read()))
    except OSError: return False
def sumtext(k,ps): x=' '.join([k,*(f'{e}={sumof(p)}' for e,p in ps.items() if p.exists())]); return x+' '+hashlib.sha256(x.encode()).hexdigest()   # the last one: a torn line cannot be read
def fits_sum(t,k,ps):   # None: no sum
    if not t: return None
    x=t.decode(errors='replace').split(' '); y=dict(z.split('=',1) for z in x[1:-1] if '=' in z)
    try: return hashlib.sha256(' '.join(x[:-1]).encode()).hexdigest()==x[-1] and x[0]==k and all(p.exists()==(e in y) and (e not in y or sumof(p,True)==y[e]) for e,p in ps.items())
    except OSError: return False
def sign(m,k): L(m,'.sum').write_text(sumtext(k.hex(),outparts(m))); L(m,'.key').write_bytes(k)   # the only place that writes a key
def mark(d):   # (boot, time of the last sync); a damaged mark is none
    x=get(d/'synced').decode(errors='replace').split()
    try: return x[0],float(x[1])
    except (IndexError,ValueError): return None
cut_=lambda x: 'the last sync failed' if x and x[0]=='failed' else 'the machine was restarted'
was=mark(OUT); keys_=list((OUT/'log').glob('*.key')); SUMMED=OUT/'lib/.summed'   # there: every key of this folder was written with a sum
if not keys_ and not DRY: SUMMED.touch()
late_=[]
if keys_ and (not was or was[0]!=BOOT):   # the machine was restarted: a key can be on disk and its file not, and the other way round
    from concurrent.futures import ThreadPoolExecutor
    def whole_(p): m=p.name[:-4]; k=fits_sum(get(L(m,'.sum')),get(p).hex(),outparts(m)); return k if k is not None else not SUMMED.exists() and bool(was) and p.stat().st_mtime<=was[1]-1
    with ThreadPoolExecutor(8) as ex: late_=[p for p,k in zip(keys_,ex.map(whole_,keys_)) if not k]
    for p in late_ if not DRY else ():
        for e in('.key','.own','.full','.below','.by','.sum'): p.with_name(p.name[:-4]+e).unlink(missing_ok=True)
    note(f'{cut_(was)}: {len(keys_)-len(late_)} results are whole, {len(late_)} are not and are compiled again')
LATE={p.name[:-4] for p in late_} if DRY else set()
if STORE and not DRY and next(STORE.glob('[0-9a-f][0-9a-f]'),None) is None: (STORE/'.summed').touch()   # as in OUT
if STORE and not DRY and (mark(STORE) or ' ')[0]!=BOOT:   # the store has a mark of its own: a new OUT must look, too
    ds=[d for a in STORE.glob('??') for d in a.iterdir()]; sw=mark(STORE) or was
    def good_(d): k=fits_sum(get(d/'sum'),d.name,{e:d/e for e in('olean','olean.server','olean.private','ilean')}); return k if k is not None else False if (STORE/'.summed').exists() else sw[0]==BOOT or d.stat().st_ctime<=sw[1]-1 if sw else not (STORE/'synced').exists()
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(8) as ex: gone=[d for d,k in zip(ds,ex.map(good_,ds)) if not k]
    for d in gone: shutil.rmtree(d,ignore_errors=True)
    if gone: note(f'{cut_(sw)}: {len(gone)} of {len(ds)} results left the store')
if not DRY and (not was or was[0]!=BOOT or STORE and (mark(STORE) or ' ')[0]!=BOOT): synced()
now_=repr(dict(LEANV=V,LINT=LINT,EXTRA=EXTRA,**({'FORM':FORM} if FORM else {}))); last=get(OUT/'with').decode()   # what the options of every file, so every key, are made with; whoever asks what fits must set the same
formin=lambda d: ast.literal_eval(get(d/'with').decode() or '{}').get('FORM','')
def refuse(d,f): sys.exit(f'START REFUSED: {d} has results of ANOTHER FORM ({f or "plain"}), now {FORM or "plain"}: they do not fit each other. Take a new OUT, or the settings of before.')
if not OFF and formin(OUT)!=FORM and next((OUT/'log').glob('*.key'),None): refuse(OUT,formin(OUT))   # OFFICIAL makes everything again that is not official
for x in map(pathlib.Path,E('MORE_LIB','').split()):
    if formin(x.resolve().parent)!=FORM: refuse(x,formin(x.resolve().parent))
for d in filter(None,(OUT,STORE)) if MEMO else ():
    if (d/'memo.wrong').exists(): sys.exit(f'START REFUSED: the memory for instance searches gave a wrong answer, so what {d} has of this form is in doubt. When that is taken away, remove {d}/memo.wrong: {get(d/"memo.wrong").decode().strip()}')
if DRY and last and last!=now_: sys.exit(f'DRY: other switches than the run in {OUT}, so the answer would be about other keys: {now_}, there {last}')
if last and last!=now_: note(f'OTHER SWITCHES than last time: {now_}, before {last}'); print(f'{OUT}: other switches than last time, so files with changed options are compiled again: {now_}, before {last}',file=sys.stderr,flush=True)
if last!=now_ and not DRY: solid(OUT/'with',now_)
obj=lambda m: OUT/'lib'/(m.replace('.','/')+'.olean')
whole=lambda m: obj(m).exists() and (not ILEAN or (OUT/'ilean'/(m+'.ilean')).exists())
def sizes(o): return ','.join(f'{x.st_size}.{x.st_mtime_ns}' for e in('','.server','.private') if (q:=pathlib.Path(str(o)+e)).exists() and (x:=q.stat()))   # so that an .olean put or changed there by hand is seen
def by(p):   # (texts, sizes, makers: its own first); without a stamp nobody is known
    x=get(p).decode().split('\n'); return (*x[0].split(' '),x[1:]) if len(x)>1 and x[0].count(' ')==1 else ('-','-',['unknown'])
def official(m,p,o): t,z,ms=by(p); return t==okey[m].hex() and z==sizes(o) and GOODMAKER.issuperset(ms)
def stamp(m,w,loose=False):   # after a compile without error; what it imports is finished
    bs=[by(L(x,'.by')) for x in sorted(set(dep[m]))]; ms=dict.fromkeys([maker(w)+' async=1'*loose,*sorted({y for b in bs for y in b[2]})])
    exact_=all(b[0]==okey[x].hex() for b,x in zip(bs,sorted(set(dep[m])))) and not any(ours_(x) for x in imp[m])
    L(m,'.by').write_text('\n'.join([f'{okey[m].hex() if exact_ else "-"} {sizes(obj(m))}',*ms]))
ours_=lambda x: x not in F and any('.'.join(x.split('.')[:i]) in root for i in range(1,x.count('.')+2))
if OFF and (k:=[(m,x) for m in order for x in imp[m] if ours_(x)]): sys.exit(f'START REFUSED: OFFICIAL needs a closed LIST: {F[k[0][0]]} imports {k[0][1]}, which is not in LIST ({len(k)} such imports)')
kept=lambda m: m not in LATE and whole(m) and get(L(m,'.key')) in((key[m],) if NAMED else (key[m],okey[m])) and (not OFF or official(m,L(m,'.by'),obj(m)))   # okey: the first form of the key, over the whole text of all imports
if STORE:   # address: everything the compile depends on, also the packages and the compiler
    x=os.stat(shutil.which(LEAN)); ref=STORE/f'compiler.{V}'; s=[tuple(map(int,get(ref).split())) or (x.st_size,x.st_mtime_ns),*((x.st_size,x.st_mtime_ns) for x in map(os.stat,MATHLIB))]; base=repr((1,V,ILEAN,s)).encode()   # another compiler finds the same entries
    if not ref.exists():
        if COMP in PIN['compiler'] or next(STORE.glob('[0-9a-f][0-9a-f]'),None) is None: DRY or solid(ref,f'{x.st_size} {x.st_mtime_ns}')
        else: print(f'!! {STORE} does not say for which compiler its places were made, and this one is not the official one: it may find nothing there. Start once with the official compiler.',file=sys.stderr,flush=True)
    ours=lambda x: x not in F and any('.'.join(x.split('.')[:i]) in root for i in range(1,x.count('.')+2))
    for m in order: full[m]=not any(ours(x) for x in imp[m]) and all(full[x] for x in dep[m])   # a file outside LIST has a text the address does not know
addr=lambda m: STORE/(k:=H(base,okey[m]).hex())[:2]/k
if STORE and os.environ.get('MISSING_MAX'):   # how much would really be compiled, before anything starts
    lack=[m for m in order if not addr(m).is_dir() and not kept(m)]; print(f'{len(lack)} of {len(F)} files are neither compiled here nor in the store; limit {os.environ["MISSING_MAX"]}',file=sys.stderr,flush=True); (OUT/'missing.txt').write_text(''.join(F[m]+'\n' for m in lack))
    if len(lack)>int(os.environ['MISSING_MAX']): sys.exit('START REFUSED: too many files would be compiled, see '+str(OUT/'missing.txt'))
true={}   # compiled from exactly these texts: `face` keeps a file though a proof below it is another one now; such a file does not go into the store
def fetch(m):
    try:
        ps=[p for p in addr(m).iterdir()]
        if not fits_(m): return False
        if E('INDEX')=='2' and ILEAN and not any(p.name=='used' for p in ps): return False
        if not any(p.name=='olean' for p in ps) or any(p.name not in('log','by','sum',*NOTES) and not p.stat().st_size for p in ps): return False
        obj(m).parent.mkdir(parents=True,exist_ok=True)
        for e in('.key','.own','.full','.below','.by','.sum'): L(m,e).unlink(missing_ok=True)   # first: broken off below, the old note would speak for the new file
        for e in(*NOTES,'asked-red','beats-red'): (OUT/'ilean'/(m+'.'+e)).unlink(missing_ok=True)   # the store may have none: then those of the old compile would lie beside the new file
        for p in ps:
            if p.name=='sum': continue
            to=L(m,'.'+p.name) if p.name in('log','by') else OUT/'ilean'/(m+'.'+p.name) if p.name in('ilean',*NOTES) else obj(m).with_name(m.split('.')[-1]+'.'+p.name); q=to.with_name(to.name+'.new'); q.unlink(missing_ok=True)
            shutil.copyfile(p,q) if p.name in('log','by') else os.link(p,q); to.unlink(missing_ok=True); q.rename(to)
    except OSError: return False
    L(m,'.full').write_bytes(okey[m]); sign(m,key[m]); L(m,'.own').write_bytes(mine[m]); return True
twin=[0,0]   # compiled though the store had the key; of these with another result
def keep(m):   # a folder of its own first, then renamed: another build sees all of it or nothing
    d=addr(m); q=STORE/'tmp'/f'{os.getpid()}.{m}'
    if d.exists() and not (OFF and not fits_(m)):
        a,b=({z for z in get(q_).decode(errors='replace').split(' ')[1:-1] if z.split('=')[0] in('olean','olean.server','olean.private','ilean')} for q_ in(L(m,'.sum'),d/'sum'))
        if b: twin[0]+=1   # one key, two results: the store keeps the first, OUT this one
        if b and a!=b: twin[1]+=1; note(f'OTHER RESULT: {F[m]}: the store has the same key with another {" ".join(sorted({z.split("=")[0] for z in a^b}))}; it stays there ({twin[1]} of {twin[0]})')
        for e in NOTES:
            u=OUT/'ilean'/(m+'.'+e)
            try: ILEAN and u.exists() and not (d/e).exists() and os.link(u,d/e)
            except OSError: pass
        return
    try:
        q.mkdir(parents=True); d.parent.mkdir(exist_ok=True); shutil.copyfile(L(m,'.log'),q/'log'); shutil.copyfile(L(m,'.by'),q/'by')
        for p in [*obj(m).parent.glob(m.split('.')[-1]+'.olean*'),*([x for x in(OUT/'ilean'/(m+'.ilean'),*(OUT/'ilean'/(m+'.'+e) for e in NOTES)) if x.exists()] if ILEAN else [])]: os.link(p,q/(p.name[len(m.split('.')[-1])+1:] if p.parent!=OUT/'ilean' else p.name[len(m)+1:])); p.chmod(0o444)
        (q/'sum').write_text(sumtext(d.name,{e:q/e for e in('olean','olean.server','olean.private','ilean')}))
        if d.exists(): d.rename(x:=STORE/'tmp'/f'{os.getpid()}.{m}.old'); shutil.rmtree(x,ignore_errors=True)   # OFFICIAL: in the place of one that does not count
        q.rename(d)
    except OSError: shutil.rmtree(q,ignore_errors=True)
def plan():   # the one definition of finished is `kept`. What a pass without failures compiles, exactly (Big.lean: forecast), and why
    why={}; pure={}
    for m in order:
        pure[m]=bool(STORE) and full[m] and all(pure[x] for x in dep[m]); k=get(L(m,'.key'))
        if kept(m): why[m]='finished'; pure[m]=pure[m] and get(L(m,'.full'))==okey[m]
        elif pure[m] and addr(m).is_dir() and lends(m): why[m]='from the store'
        elif OFF and whole(m) and k==key[m]: why[m]='finished, but not official'
        else: why[m]='never compiled without error' if not k else 'its files are missing' if not whole(m) else 'its own text or options changed' if get(L(m,'.own'))!=mine[m] else 'what it imports changed'
    return why
def fits_(m): d=addr(m); return official(m,d/'by',d/'olean') if OFF else (x:=by(d/'by')[2])[0]=='unknown' or f' packages={PACK} ' in x[0] and all(formof(y)==FORM for y in x)
def lends(m):   # what `fetch` asks before it takes something
    ps=[*addr(m).iterdir()]; return fits_(m) and not(E('INDEX')=='2' and ILEAN and not any(p.name=='used' for p in ps)) and any(p.name=='olean' for p in ps) and all(p.name in('log','by','sum',*NOTES) or p.stat().st_size for p in ps)
T={}; MEM={}
for p in [*map(pathlib.Path,E('TIMES','').split()),*([STORE/'times.tsv'] if STORE else []),OUT/'times.tsv']:
    for l in p.open() if p.exists() else ():
        try: x=l.split('\t'); ok_=len(x)>4 and x[1]!='error' and float(x[3]) and (mb_:=int(x[4]) or 10**9)
        except ValueError: continue   # torn by a power cut
        if ok_: T[x[0]]=float(x[3]); MEM[x[0]]=min(mb_,MEM.get(x[0],10**9))   # a shared process tells its whole memory: the least is nearest
late={}; skip={}; PLAN=plan(); SAID={m for m,w in PLAN.items() if w not in('finished','from the store')}; began=set()
h_=lambda ms:sum(T.get(F[m]) or 3+.028*txt[m].count(b'\n') for m in ms)/3600
said=f"START: {sum(w=='finished' for w in PLAN.values())} of {len(F)} files are finished ({sum(L(m,'.key').exists() for m in F)} have a key), {sum(w=='from the store' for w in PLAN.values())} come from the store, {len(SAID)} are to compile, {h_(SAID):.1f} processor h: "+'; '.join(f'{n_} {w}, {h_([m for m in SAID if PLAN[m]==w]):.1f} h' for w,n_ in collections.Counter(PLAN[m] for m in SAID).most_common())
if E('ASKED')=='1': said+=f"; {sum(w=='finished' and not (OUT/'ilean'/(m+'.asked')).exists() for m,w in PLAN.items())} finished ones have no notes and get none in this run"
said+=f'; counted with {now_}; made by {maker(True)}'
if not OFF:
    for m,w in PLAN.items():
        if w=='finished' and (k:=[f for y in by(L(m,'.by'))[2] if (f:=formof(y))!=FORM and y!='unknown']): refuse(OUT,k[0])   # compiled before the forms were in the keys
(OUT/'start.tsv').write_text(''.join(F[m]+'\t'+w+'\n' for m,w in PLAN.items())); print(said,file=sys.stderr,flush=True)
use=[(m,L(m,'.by') if w=='finished' else addr(m)/'by') for m,w in PLAN.items() if w in('finished','from the store')]; oth=collections.Counter(); ours2=[dict(x.split('=',1) for x in maker(w).split()) for w in(False,True)]; n_=0
for m,p in use:
    x=by(p)[2][0]
    if x=='unknown': oth['without a stamp']+=1; continue
    x=dict(y.split('=',1) for y in x.split()); y=ours2[x['by']!='lean']; d_=[{'by':'worker'}.get(k,k) for k in dict.fromkeys([*x,*y]) if x.get(k)!=y.get(k)]; n_+=bool(d_); oth.update(d_)
if oth: said+=(k:=f"; {n_} results made with another "+(', '.join(f'{a} ({b})' for a,b in oth.items() if a!='without a stamp') or 'compiler')+f", used; {oth['without a stamp']} without a stamp, used"); print('STAMPS: '+k[2:],file=sys.stderr,flush=True)
if E('ASKED')=='1' and (k:=sum(not (p.with_name('asks') if p.name=='by' else OUT/'ilean'/(m+'.asks')).exists() for m,p in use)): said+=(x:=f'; !! ASKED=1: {k} of {len(use)} results that are used have NO NOTES and get none in this run'); print(x[2:],file=sys.stderr,flush=True)
if E('BEATS')=='1':
    k=[F[m] for m,p in use if not beaten(p.with_name('beats') if p.name=='by' else OUT/'ilean'/(m+'.beats'))]
    if not DRY: (OUT/'beats.none').write_text(''.join(x+'\n' for x in k))
    if k: said+=(x:=f'; !! BEATS=1: {len(k)} of {len(use)} results that are used have NO RECORD of heartbeats, or a cut one, and get none in this run'+('' if DRY else f': {OUT}/beats.none')); print(x[2:],file=sys.stderr,flush=True)
if DRY: END[0]=0; sys.exit(0)
note(said)
HEADS=E('HEADS')=='1'; UP=OUT/'heads'; WAS=OUT/'heads.was'; HOPT=['-Ddebug.proofAsSorry=true','-Dwarn.sorry=false']
if HEADS and (OLD or OWED or EXTRA or not NAMED): sys.exit('START REFUSED: HEADS=1 goes with none of OLD, OWED, EXTRA, TRACE, and not with an old folder without module names')
up={}; via={}; lifted=set(); number={}   # up: what lies in UP/lib and is no result -> the failed files it rests on; via: what is compiled there now, `heads` or `rests`; number: of the failed files
if UP.exists():
    if get(UP/'heads.tsv'): shutil.rmtree(WAS,ignore_errors=True); UP.rename(WAS)
    else: shutil.rmtree(UP)
if HEADS:
    for d in('lib','log'): (UP/d).mkdir(parents=True)
    HTAB=open(UP/'heads.tsv','a',buffering=1)
hpath=':'.join([str(UP/'lib'),*path.split(':')[1:]]); at_=lambda d,m: d/(m.replace('.','/')+'.olean'); logof=lambda m: UP/'log'/(m+'.log') if m in via else L(m,'.log')
def lay(x):   # a real result beside the heads, as a link
    a,b=at_(OUT/'lib',x),at_(UP/'lib',x); b.parent.mkdir(parents=True,exist_ok=True)
    for e in('.olean','.olean.server','.olean.private'):
        if a.with_suffix(e).exists():
            try: os.link(a.with_suffix(e),b.with_suffix(e))
            except OSError: shutil.copyfile(a.with_suffix(e),b.with_suffix(e))
def lift(m):   # all that m imports, down to the last one; Lean looks for all files of one tree in one folder
    todo=[*imp[m]]
    while todo:
        x=todo.pop()
        if x in up or x in lifted: continue   # what it imports is there already
        lifted.add(x)
        if obj(x).exists(): lay(x); todo+=imp[x] if x in imp else re.findall(r'^(?:public )?(?:meta )?import (?:all )?(\S+)',get(SRC/(x.replace('.','/')+'.lean')).decode(),re.M)
def rests_on(m): return frozenset().union(*(up[x] for x in dep[m] if x in up))
def tab(m,what,cpu=0,on=frozenset()): HTAB.write('\t'.join([F[m],what,str(cpu),','.join(map(str,sorted(number[x] for x in on))),key[m].hex(),str(number[m]) if what in('heads','broken') else ''])+'\n')
def heads(m):   # m has failed: its heads next
    number[m]=len(number); via[m]='heads'; lift(m); note(f'{F[m]} fails: its heads are compiled, what stands above goes on'); begin(m,False)
def upper(m,s):   # what was compiled in UP is through
    what=via.pop(m); lg=get(UP/'log'/(m+'.log')).decode(errors='replace'); u=re.search(r'^USAGE (\S+) (\d+)$',lg,re.M); cpu,mem=(float(u[1]),int(u[2])) if u else (0,0); on=rests_on(m)
    if what=='heads':
        if s!='error': up[m]=on|{m}
        else: note(f'{F[m]}: its heads fail too, what stands above waits')
        tab(m,'broken' if s=='error' else 'heads',cpu,on|{m}); return done(m,'error')
    told[2]+=COST[m]; rows.append((F[m],'error' if s=='error' else 'rests',round(time.time()-t,1),cpu,mem,lg.count(': warning')))
    if s!='error': up[m]=on; tab(m,'rests',cpu,on); return done(m,'rests')
    for e in('.key','.own','.full','.below','.by','.sum'): L(m,e).unlink(missing_ok=True)   # as after any failed compile
    L(m,'.log').write_text(lg+'RESTS ON HEADS of '+' '.join(sorted(F[x] for x in on)[:20])+'\n'); tab(m,'red',cpu,on); fails(m); heads(m)
was={}; view_={}; again_=collections.Counter()
if (WAS/'heads.tsv').exists():
    k={}; names_={}
    for l in open(WAS/'heads.tsv'):
        x=l.rstrip('\n').split('\t')
        if len(x)!=6 or not re.fullmatch(r'\d*',x[5]) or x[1] in('heads','broken') and not x[5] or not re.fullmatch(r'[\d,]*',x[3]): continue   # torn by a power cut
        y=mod(x[0]); ns=[int(i) for i in x[3].split(',') if i]
        if x[1] in('heads','broken'): k[y]=x[1]; names_[int(x[5])]=y
        else: was[y]=(x[1],ns,x[4])
    wasfailed=k; was={y:(a,[names_[i] for i in ns if i in names_],h) for y,(a,ns,h) in was.items()}
else: wasfailed={}
def view(p):   # what a file shows those above it, without the proofs of theorems, what Lean made only inside them (reuse/src/facts.rs, `inside`) and the axioms they use. Constants lie in the order of a hash table: sorted
    x=subprocess.run([str(pathlib.Path(__file__).resolve().parent.parent/'reuse/target/release/reuse'),'facts',str(p)],env={**os.environ,'LOOSE':'1'},capture_output=True,text=True)
    if x.returncode: raise OSError(x.stderr[:200])
    k=[l for l in x.stdout.split('\n') if 'exportedAxiomsExt' not in l.split('\t')[0]]; c=lambda l: l.split('\t')[0] in('constant','code'); return sorted(filter(c,k))+[l for l in k if not c(l)]
def later(m,s):   # m played a part in the last run with heads
    if m in wasfailed and s=='ok':
        try: a,b=view(at_(WAS/'lib',m)),view(obj(m)); view_[m]='same' if a==b else 'other: '+' '.join(sorted({' '.join(l.split('\t')[:2]) for l in set(a)^set(b)})[:3] or ['order'])
        except OSError: view_[m]='not compared' if wasfailed[m]=='heads' else 'had no heads'
        k=sum(m in on and a=='rests' and y in F and key[y].hex()==h and all(view_.get(x)=='same' for x in on) for y,(a,on,h) in was.items())
        note(x:=f'REPAIRED: {F[m]}, against its heads: {view_[m]}'+(f'. {k} files that were green on heads now have the same input as then; they are compiled again all the same' if k else '')); print(x,file=sys.stderr,flush=True)
    if m in was and s in('ok','error') and m not in up and was[m][0] in('rests','red') and all(state.get(x)=='ok' for x in dep[m]):
        a,on,h=was[m]; how='its text or statements below changed' if key[m].hex()!=h else next((view_.get(x,'not repaired') for x in on if view_.get(x)!='same'),'same'); again_[a,s,how=='same']+=1
        with open(OUT/'heads.again.tsv','a') as q: q.write('\t'.join([F[m],a,s,how])+'\n')
        if how=='same' and a=='rests' and s=='error': note(x:=f'HEADS WRONG: {F[m]} was green on heads and fails on the real files, which show the same'); print(x,file=sys.stderr,flush=True)
for m in reversed(order): late[m]=(0 if kept(m) else T.get(F[m]) or 3+.028*txt[m].count(b'\n'))+max((late[y] for y in rev[m]),default=0)
if OWED:
    old={str(p.relative_to(OWED))[:-5].replace('/','.'):p.read_text() for p in pathlib.Path(OWED).rglob('*.lean')}; IM=lambda D:{m:re.findall(r'^(?:public )?(?:meta )?import (?:all )?(\S+)',x,re.M) for m,x in D.items()}
    new={m:b.decode() for m,b in txt.items()}; why,_=runpy.run_path(str(pathlib.Path(__file__).with_name('owed.py')))['owed']({m:x for m,x in old.items() if m in F or not (SRC/(m.replace('.','/')+'.lean')).exists()},new,IM(old),IM(new),lambda x:x in old or x in new,face)
    skip={m for m,w in why.items() if m in old and not kept(m) and (w=='' or w=='needed' and whole(m) and get(L(m,'.own'))==mine[m])}   # needed below, but there is an older compile of the same text
    (OUT/'owed.txt').write_text(''.join(F[m]+'\n' for m in sorted(skip)))
COST={m:0 if kept(m) else T.get(F[m]) or 3+.028*txt[m].count(b'\n') for m in order}; EARLY=bool(os.environ.get('EARLY')); ASIDE=set(os.environ.get('ASIDE','').split('\n')); told=[0,0,0.,[]]; red={}; LIVE=bool(os.environ.get('LIVE')); WATCHED=int(E('WATCHED') or 0)
def behind(ms):   # everything above these files, and the longest chain in it
    seen=set(); todo=list(ms)
    while todo:
        for y in rev[todo.pop()]:
            if y not in seen: seen.add(y); todo.append(y)
    return seen
def fails(m):
    told[0]=0   # now.json says it at the next turn, not up to 20 s later
    lg=(OUT/'log'/(m+'.log')).read_text(errors='replace'); x=re.search(r'\.lean:(\d+):\d+: error[^:]*: ((?:.|\n){0,400})',lg); b=behind([m])
    red[m]=dict(at=round(time.time()),file=F[m],line=int(x[1]) if x else 0,message=' '.join((x[2] if x else lg[-300:] or 'no message').split())[:300],behind=len(b),cpu=round(sum(COST[y] for y in b)),chain=round(max((late[y] for y in rev[m]),default=0)))
def heard():   # the failed files `auto watch` told in an earlier call: somebody has started it again since (watch.rs)
    try: x=json.loads(get(OUT/'watched.json') or b'{}')
    except ValueError: x={}
    return set(x.get('failing',[])) if x.get('since')==t0 else set()
def live(end=None,force=False):   # returns True: better stop now
    t=time.time()
    if not force and end is None and t-told[0]<20: return
    told[0]=t; ds=told[3]; stretch=sorted(ds)[len(ds)//2] if len(ds)>20 else 1.; wall=t-t0; rest=[m for m in F if m not in state]
    stuck=[m for m in red if F[m] not in ASIDE and m not in up and via.get(m)!='heads']; wait=behind(stuck); W=C=0
    if wait: W=sum(COST[y] for y in wait if y not in state or state[y]=='needs'); C=max((late[y] for m in stuck for y in rev[m]),default=0)
    R=sum(COST[m] for m in rest if m not in wait); chain=max((late[m] for m in rest if m not in wait),default=0); speed=told[2]/wall if wall>600 and told[2]>600 else .7*J; el=sum(t-r[0] for r in run.values())
    q=OUT/'now.json.new'; q.write_text(json.dumps(dict(pid=os.getpid(),since=t0,at=t,moved=told[1] or t0,of=len(F),done=len(state),compiled=sum(1 for r in rows if r[2]),jobs=J,left_files=sum(1 for m in rest if COST[m]),left_cpu=round(R),chain=round(chain),eta=round(max(R/speed,chain*min(max(stretch,1),6))),stretch=round(stretch,2),waiting_cpu=round(W),open={F[m]:[r[0],round(COST[m])] for m,r in run.items()},failing=list(red.values()),heads=[F[m] for m in up if state.get(m)=='error'],rests=sum(v=='rests' for v in state.values()),rests_cpu=round(sum(COST[m] for m,v in state.items() if v=='rests')),end=end))); q.rename(OUT/'now.json')
    if WATCHED and end is None and rest and (k:=[F[m] for m in red if t-red[m]['at']>WATCHED]) and (k:=sorted(set(k)-heard())):
        note(x:=f'NOBODY HEARD of {len(k)} failed files for {WATCHED} s ({k[0]}): stopped'); print(x,file=sys.stderr,flush=True); return True
    if EARLY and W and end is None and rest:   # by the clock: first the rest, then what waits; or both side by side. It costs what is open now and a new start.
        gain=R/speed+max(W/speed,C)-max((R+W)/speed,C); return gain>2*(300+el/J)
GOOD=('ok','owed','old') if OWED else ('ok',); ready=[]
rank={}; FIRST=E('FIRST')   # files to see early, with all they import, in this order; among those of one line, and after all of them, the longest chain goes first
if FIRST:
    fs_=[mod(l) for l in open(FIRST).read().split('\n') if l]; note(x:=f'FIRST: {sum(m in F for m in fs_)} of {len(fs_)} files of {FIRST} are in LIST'); print(x,file=sys.stderr,flush=True)
    for i_,m in enumerate(fs_):
        todo=[m] if m in F else []
        while todo:
            if (x:=todo.pop()) not in rank: rank[x]=i_; todo+=dep[x]
put=lambda m: heapq.heappush(ready,(any(x in up for x in dep[m]),rank.get(m,len(F)),-late[m],m))   # what would rest on heads comes last: it is compiled again in any case (Alarm.lean: good_first)
for m in F: n[m] or put(m)
class Rows(list):   # every row is on disk at once, so a stopped night run loses nothing
    h=open(OUT/'times.tsv','a',buffering=1)
    def append(self,r):
        super().append(r); self.h.write('\t'.join(map(str,r))+'\n')
        if LIVE: print('@@',r[0],r[1],sep='\t',flush=True)   # `auto` says at once what fails
rows=Rows()
def done(m,s):
    state[m]=s; told[1]=time.time()
    if s=='error' and m not in red: fails(m)
    if m in was or m in wasfailed: later(m,s)
    for y in rev[m]:
        n[y]-=1
        if n[y]==0: put(y)
ASKED=E('ASKED')=='1' and ILEAN and V=='434'
if ASKED and not pathlib.Path(__file__).resolve().with_name('asked.so').exists(): sys.exit('START REFUSED: ASKED=1, but there is no asked.so beside build.py')   # `lean` would only warn and write no notes
for k in('BEATS','CMDS'):
    if E(k,'') not in('','0','1'): sys.exit(f'START REFUSED: {k} is 0 or 1')
    if E(k)=='1' and not ASKED: sys.exit(f'START REFUSED: {k}=1 needs ASKED=1 and ILEAN=1')
if E('BEATS')=='1' and ASYNC: sys.exit('START REFUSED: BEATS=1 needs ASYNC=0: else the proofs run in other threads')
if E('CMDS')=='1' and MEMO: sys.exit('START REFUSED: CMDS=1 does not go with MEMO: a remembered answer hides questions')
STATE='0'
if ASKED: STATE=hashlib.sha256(repr((V,PACK,[x for x in SET if x[0]!='LD_PRELOAD'],*([FORM] if FORM else []))).encode()).hexdigest()[:16]   # what a compile sees besides texts and options: the packages by content, settings, and the form. It goes into the notes, and `reuse` takes only notes with the state of now. Not in it: compiler, worker, INDEX, recorder. Another one of these counts as the same until the last run (OFFICIAL); what the notes hold says their own mark (asked.c)
exact={}   # compiled from exactly these texts, down to the last import: only such a result can be an old one for REUSE
def exactly(m): return ASKED and all(exact.get(x) for x in dep[m]) and not any(ours_(x) for x in imp[m])
REUSE=E('REUSE') or ''; said_={}; RP=[None]; TSV=OUT/'reuse.tsv'
if REUSE:
    RB=pathlib.Path(__file__).resolve().parent.parent/'reuse/target/release/reuse'
    if not RB.exists(): sys.exit(f'START REFUSED: REUSE without {RB}')
    if REUSE not in('1','skip') or not ASKED or not E('REUSE_FROM') or not E('REUSE_SRC') or pathlib.Path(E('REUSE_FROM')).resolve()==OUT: sys.exit('START REFUSED: REUSE=1 or skip needs ASKED=1, ILEAN=1, REUSE_FROM (another folder than OUT) and REUSE_SRC')
    RO,RS=(pathlib.Path(E(x)).resolve() for x in('REUSE_FROM','REUSE_SRC')); WITH_=hashlib.sha256(get(RB)+(STATE+REC).encode()).hexdigest()[:16]   # a record speaks for one checker and one recorder
    if get(TSV.with_name('reuse.tsv.with')).decode() not in('',WITH_): sys.exit(f'START REFUSED: {TSV} was written with other tools; put it aside')
    TSV.with_name('reuse.tsv.with').write_text(WITH_)
    if REUSE=='skip':
        good=wrong=0
        for p in filter(None,E('REUSE_RECORD','').split(':')):
            if get(pathlib.Path(p+'.with')).decode()!=WITH_: sys.exit(f'START REFUSED: {p} was not made with the present tools')
            for l in open(p):
                x=l.rstrip('\n').split('\t')
                if x[1]=='same' and x[2]!='skipped': good+=x[2]=='same'; wrong+=x[2]!='same'
        if wrong or good<int(E('REUSE_MIN') or 1000): sys.exit(f'START REFUSED: REUSE=skip, but the record has {good} right and {wrong} wrong; needed: {E("REUSE_MIN") or 1000} and 0')
        note(f'REUSE=skip on a record of {good} right, 0 wrong')
    sys.setrecursionlimit(10**6); ro={}; ri_={}; ol_={}; ord_=[{},{}]
    def rimp(x):   # imports in the old text
        if x not in ri_: ri_[x]=re.findall(r'^(?:public )?(?:meta )?import (?:all )?(\S+)',get(RS/(x.replace('.','/')+'.lean')).decode(),re.M)
        return ri_[x]
    def olead(x):   # `lead` and `turned`, of the old text
        if x not in ol_: a=rimp(x); ol_[x]=(olead(a[0])[0] if a else x,x=='Mathlib' or any([olead(y)[1] for y in a]))
        return ol_[x]
    def oturned(m): a,b=olead(m); return b and a!='Mathlib' and not re.search(rb'^module\s*$',get(RS/F[m]),re.M)
    nimp=lambda x: imp[x] if x in imp else re.findall(r'^(?:public )?(?:meta )?import (?:all )?(\S+)',get(SRC/(x.replace('.','/')+'.lean')).decode(),re.M)
    def tree(i,f,x):   # one sum for all import lines at and below x
        if x not in ord_[i]: ord_[i][x]=H(x.encode(),*(tree(i,f,y) for y in f(x)))
        return ord_[i][x]
    def loads(f,m):   # what Lean loads for m, in its order
        seen={m}; out=[]; st=[(m,iter(f(m)))]
        while st:
            for y in st[-1][1]:
                if y not in seen: seen.add(y); st.append((y,iter(f(y)))); break
            else: out.append(st.pop()[0])
        return out[:-1]
    def reordered(m):   # nothing but the order of loading changed, or that of the packages: compiled again. Where files came or went, `reuse` compares the answers in their order (38% of gln's files load the common rest in another order after a day of deletions)
        if oturned(m)!=turned(m): return True
        if tree(0,rimp,m)==tree(1,nimp,m): return False
        a,b=loads(rimp,m),loads(nimp,m); s=set(a); t=set(b); pk=lambda v,w:[x for i,x in enumerate(v) if not (w/(x.replace('.','/')+'.lean')).exists() and not (x.startswith('Mathlib.') and i>(v.index('Mathlib') if 'Mathlib' in s&t else len(v)))]
        return a!=b and (s==t or pk(a,RS)!=pk(b,SRC))
    def rold(m):   # (okey, fo, is it the one it was compiled from) of the old text, as above
        if m not in ro:
            b=get(RS/(m.replace('.','/')+'.lean')); im=re.findall(r'^(?:public )?(?:meta )?import (?:all )?(\S+)',b.decode(),re.M); ds=[rold(x) for x in sorted({x for x in im if (RS/(x.replace('.','/')+'.lean')).exists()})]
            fl,ff=(' '.join(f(m)).encode()+FKEY for f in(flags,facing)); fl+=b' order'*oturned(m); lo=b''.join(x[1] for x in ds); k=H(b,fl,lo); ro[m]=k,H(b,ff,lo),bool(b) and get(RO/'log'/(m+'.below'))==k and all(x[2] for x in ds)
        return ro[m]
    def tell(*a):
        p=RP[0]
        if p is None or p.poll() is not None: p=RP[0]=subprocess.Popen([str(RB),'serve',str(RO/'lib'),str(OUT/'lib'),STATE],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        try: p.stdin.write('\t'.join(map(str,a))+'\n'); p.stdin.flush(); r=p.stdout.readline()
        except OSError: r=''
        r=r.rstrip('\n').split('\t') if r else ['compile','the checker ended'] if a[0]=='check' else ['the checker ended']   # an ended checker never says that two results are equal
        try: big=int(open(f'/proc/{p.pid}/statm').read().split()[1])>int(E('REUSE_MB') or 3000)*256
        except (OSError,IndexError): big=False
        if big: p.stdin.close(); p.wait(); RP[0]=None
        return r
    def judge(m):   # an old result counts only if its settings are known and are those of now: its stamp says the form (compiler, ASYNC, MEMO ..); options, LINT and EXTRA are in the key that `rold` makes anew; packages and LEAN_* in the state of the notes, with the form once more
        ms=by(RO/'log'/(m+'.by'))[2]
        return ['compile','old result without a stamp'] if 'unknown' in ms else ['compile','old result of another form'] if any(formof(y)!=FORM for y in ms) else ['compile','old result not of one text'] if not rold(m)[2] else ['compile','notes of another recorder than the record'] if REUSE=='skip' and f' recorder={REC} ' not in by(RO/'log'/(m+'.by'))[2][0] else ['compile','imports not of one text'] if not exactly(m) else ['compile','another order of imports'] if (x:=tell('check',F[m],RS/F[m],SRC/F[m],RO/'ilean'/(m+'.asks')))[0]=='same' and reordered(m) else x
    def told_(m,result,parts=''):
        s=said_.pop(m)
        with open(TSV,'a') as h: h.write('\t'.join([F[m],s[0],result,' '.join(s[1:])[:200],parts[:200]])+'\n')
        if s[0]=='same' and result not in('same','skipped'): said_[0]=1; note(x:=f'REUSE WRONG: {F[m]} was said to be the same and is not: {result} {parts[:200]}'); print(x,file=sys.stderr,flush=True)
    def compared(m,s):   # after the compile
        if s=='error': return told_(m,'error')
        x=[p for p in tell('differ',F[m])[0].split() if p[0]!='(']; told_(m,'other' if x else 'same',' '.join(x))
    def linked(m):   # the old result in the place of a compile
        for d,ps in((obj(m).parent,[*(RO/'lib'/F[m]).parent.glob(m.split('.')[-1]+'.olean*')]),(OUT/'ilean',[p for e in('ilean',*NOTES) if (p:=RO/'ilean'/(m+'.'+e)).exists()])):
            for p in ps:
                q=d/(p.name+'.new'); q.unlink(missing_ok=True)
                try: os.link(p,q)
                except OSError: shutil.copyfile(p,q)
                q.replace(d/p.name)
        shutil.copyfile(RO/'log'/(m+'.log'),L(m,'.log')); (RO/'log'/(m+'.by')).exists() and shutil.copyfile(RO/'log'/(m+'.by'),L(m,'.by')); L(m,'.below').write_bytes(okey[m]); sign(m,key[m]); L(m,'.own').write_bytes(mine[m]); exact[m]=True
ask=lambda red=False,loose=False: ['env','LD_PRELOAD='+str(pathlib.Path(__file__).resolve().with_name('asked.so')),'ASKED='+str(OUT/'ilean'),'ASKED_STATE='+STATE,*(['ASKED_RED=1'] if red else []),*(f'ASKED_{k}=1' for k in('BEATS','CMDS') if E(k)=='1' and not loose)] if ASKED else []
LIMITS=re.compile(r'maximum number of heartbeats|deterministic\)? timeout|maximum recursion depth|deep recursion')   # the last one: the kernel, whose stack is another one in a thread
def limit(lg):   # the first error that is a limit, or ''. Only errors count, a warning may quote such words
    for x in re.split(r'^(?=\S.*?\.lean:\d+:\d+: |\{")',lg,flags=re.M):
        if (re.match(r'\S.*?\.lean:\d+:\d+: error',x) or x[:2]=='{"' and '"severity":"error"' in x) and LIMITS.search(x): return ' '.join(x.split())[:300]
    return ''
threads={}   # files that are tried once more without Elab.async=false, and the limit they met with it
def passed_(m,fl,who): passed(m,[x for x in fl if not x.startswith('--root=')],who); return fl
def start(m,bad,named=NAMED):
    if not disk_(): held.append((start,m,bad,named)); return
    # named: with the module's real name. Without it a proof costs up to 1% more heartbeats; so in an old folder a file that fails at the limit is tried once more with it.
    u=m in via; o=at_(UP/'lib',m) if u else obj(m); il=OUT/'ilean'/(m+'.ilean'); fl=[x for x in flags(m) if m not in threads or x!='-DElab.async=false']+(HOPT if via.get(m)=='heads' else [])+([f'--root={SRC}'] if named else []); o.parent.mkdir(parents=True,exist_ok=True)
    c=['bwrap','--unshare-net','--unshare-pid','--die-with-parent','--ro-bind','/','/','--dev','/dev','--proc','/proc',*HIDE,*(['--bind',str(UP/'lib'),str(UP/'lib')] if u else ['--bind',str(OUT/'lib'),str(OUT/'lib'),'--bind',str(OUT/'ilean'),str(OUT/'ilean')]),'--chdir','/',
       '--setenv','LEAN_PATH',hpath if u else path,'nice','-n','19','python3','-I','-c',W,'timeout',str(TIMEOUT),*([] if u else ask(True,m in threads)),LEAN,*passed_(m,fl,'lean'),'-o',str(o),*(['-i',str(il)] if ILEAN and not u else []),str(SRC/F[m])]
    p=subprocess.Popen(c,stdout=open(logof(m),'w'),stderr=subprocess.STDOUT); run[m]=(time.time(),None,bad,named)
    threading.Thread(target=lambda:Q.put((m,p.wait(),None)),daemon=True).start()
opts_={}; optsof={}   # options really passed: OUT/options.tsv (number, options), OUT/options.of.tsv (file, number, by whom)
for l in get(OUT/'options.tsv').decode().splitlines():
    if re.match(r'[0-9]+\t',l): opts_[l.split('\t',1)[1]]=int(l.split('\t')[0])
def passed(m,xs,who):
    k=' '.join(xs)
    if k not in opts_:
        opts_[k]=max(opts_.values(),default=0)+1; solid(OUT/'options.tsv',''.join(f'{n_}\t{x}\n' for x,n_ in opts_.items()))   # on disk before a file names the number
    if optsof.get(m)!=(opts_[k],who):
        optsof[m]=(opts_[k],who)
        with open(OUT/'options.of.tsv','a') as h: h.write(f'{F[m]}\t{opts_[k]}\t{who}\n')
Q=queue.Queue(); MB=int(os.environ.get('SHARED_MB','12000')); pool={}; crashes=[]; watched=set(); saw=threading.Condition(); byshared=0; TC=str(pathlib.Path(LEAN).parent.parent)
SHARED=os.environ.get('SHARED')!='0' and (not OFF or WORK in PIN['worker']) and NAMED and not EXTRA and bool(MATHLIB) and sum(not kept(m) for m in F)>2
if SHARED and not (HERE/'worker').exists(): SHARED=False; print(f'no {HERE}/worker: every file is compiled alone',file=sys.stderr)
odd=OUT/'memo.odd.tsv'; before_=sum(int(l.split('\t')[1]) for l in get(odd).decode().splitlines()) if MEMO else 0   # different answers of earlier starts count too
stopnow=lambda: bool(wrong) and before_+sum(x[2] for x in wrong)>=MSTOP
wrong=[]   # lines of the watch that say more than `0 different`
def watch(w):   # MEMO_WATCH: the worker says one line per file, before the line with its result
    with open(OUT/'shared.err','a') as h:
        for l in w.stderr:
            h.write(l); h.flush()
            if not l.startswith('memo: watch'): continue
            x=re.fullmatch(r'memo: watch (.+): \d+ hits so far, \d+ searched again, (\d+) different, \d+ us\s*',l)
            with saw: (watched.add((id(w),re.sub('[«»]','',x[1]))) if x and x[2]=='0' else wrong.append((x[1] if x else '',l.strip(),int(x[2]) if x else MSTOP)),x and x[2]!='0' and watched.add((id(w),re.sub('[«»]','',x[1])))); saw.notify_all()
            if stopnow(): Q.put((None,'memo',w))
def memowrong():   # nothing is stored any more
    m,l,_=wrong[-1]; m=re.sub('[«»]','',m); x=f'MEMO WRONG: {F.get(m,m)}: {l}'+(f'; with those of {odd} that makes {before_+sum(x[2] for x in wrong)}, MEMO_STOP={MSTOP}' if MSTOP>1 else ''); print(x,file=sys.stderr,flush=True); note(x)
    for d in filter(None,(OUT,STORE)): solid(d/'memo.wrong',x+'\n')
    live(end='memo wrong'); print(f'NOT GREEN: stopped, a remembered instance search gave another answer. What was made with MEMO in {OUT}'+(f' and {STORE}' if STORE else '')+f' (form {FORM}) is in doubt.',flush=True)
    for w in {r[1] for r in run.values() if r[1]}|set(pool.values()): w.kill()
    os._exit(2)   # what `lean` runs alone ends with this process
def worker(stack,u):   # one process per stack size (--tstack); started here, in the main thread: --die-with-parent looks at the thread
    c=['bwrap','--unshare-net','--unshare-pid','--die-with-parent','--ro-bind','/','/','--dev','/dev','--proc','/proc',*HIDE,*(['--bind',str(UP/'lib'),str(UP/'lib')] if u else ['--bind',str(OUT/'lib'),str(OUT/'lib'),'--bind',str(OUT/'ilean'),str(OUT/'ilean')]),'--chdir','/',
       '--setenv','INDEX','0' if u or E('INDEX','0') in('','0') else '1','--setenv','LEAN_PATH',hpath if u else path,'--setenv','LD_LIBRARY_PATH',f'{TC}/lib/lean:{TC}/lib','--setenv','PATH',f"{TC}/bin:{os.environ['PATH']}",'nice','-n','19',*([] if u else ask()),str(HERE/'worker'),'Mathlib',*stack]
    w=subprocess.Popen(c,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE if WATCH else open(OUT/'shared.err','a'),text=True)
    if WATCH: threading.Thread(target=watch,args=(w,),daemon=True).start()
    def read():
        for l in w.stdout:
            if l.startswith('@@\t') and l.endswith('\n'): x=l.rstrip('\n').split('\t'); Q.put((x[1],x[2:],w))
        w.wait(); Q.put((None,None,w))
    threading.Thread(target=read,daemon=True).start(); return w
def availkb(t):   # of /proc/meminfo; what cannot be read ends the run, it is never 0
    x=re.search(r'^MemAvailable:\s*(\d+) kB$',t,re.M); return int(x[1]) if x else sys.exit('/proc/meminfo: MemAvailable cannot be read')
def avail(): return availkb(open('/proc/meminfo').read())/2**20
def diskfree(): return min(shutil.disk_usage(d).free for d in filter(None,(OUT,STORE)))/2**30
full_disk=[0.,0.]   # since when it waits for room on the disk; last line about it
large=lambda m: BIG<MEM.get(F[m],0)<10**9
size={}; tight=[0.,0.,0]   # RssAnon of a shared process at its last file; since when it holds back, last line about it, how often
held=[]   # heads and second tries that wait for the disk: they do not come through `ready`
def disk_():   # is there room on the disk? Says so when it begins and ends to wait
    if (a:=diskfree())<DISK:
        t=time.time(); full_disk[0]=full_disk[0] or t
        if t-full_disk[1]>PULSE: full_disk[1]=t; note(x:=f'WAITS FOR THE DISK: {a:.1f} GB free, under DISK_GB={DISK:g}; no new file starts, {len(run)} run'); print(x,file=sys.stderr,flush=True)
        return False
    if full_disk[0]: note(x:=f'{a:.1f} GB free on the disk: goes on after {time.time()-full_disk[0]:.0f} s'); print(x,file=sys.stderr,flush=True); full_disk[:]=[0.,0.]
    return True
def room(m):   # may this file start now?
    if not disk_(): return False
    if not run: return True
    if large(m) and any(large(x) for x in run): aside.append(m); return False
    a=avail(); need=LOW+(BIG/1024 if large(m) else 0)
    if LOW<=a<need: aside.append(m); return False   # smaller ones go on
    if a>=need:
        if tight[0]: note(f'{a:.1f} GB available: goes on after {time.time()-tight[0]:.0f} s'); tight[0]=0
        return True
    t=time.time()
    if not tight[0]: tight[0]=t; tight[2]+=1
    if t-tight[1]>60: tight[1]=t; note(f'holds back: {a:.1f} GB available, under {need:.0f}; {len(run)} files run')
    for w in list(pool.values()):
        if size.get(w,0)>3000: retire(w)
    return False
def below_me():   # processor ticks of every process below this one; is one of them stopped by a signal (then nobody is stuck, somebody holds it)
    up_={}; tk={}; st_={}
    for d in os.listdir('/proc'):
        if not d.isdigit(): continue
        try: x=open(f'/proc/{d}/stat').read().rsplit(')',1)[1].split()
        except (OSError,IndexError): continue   # it has ended meanwhile
        up_[int(d)]=int(x[1]); tk[int(d)]=int(x[11])+int(x[12]); st_[int(d)]=x[0]
    kids=collections.defaultdict(list); [kids[p].append(d) for d,p in up_.items()]; q=[os.getpid()]; r=[]
    while q: k=kids[q.pop()]; r+=k; q+=k
    return {d:tk[d] for d in r},any(st_[d] in 'Tt' for d in r)
def net():   # the last net, a thread of its own: also when the main thread is what waits. Counts looks, not the clock: a machine that slept is not stuck
    was=None; n=0; hit=set(); tick=STILL/10
    while True:
        time.sleep(tick); t_,held_=below_me(); open_=list(run.items()); now_=(len(state),sorted((m,r[0]) for m,r in open_))
        used=sum(max(0,c-(was[1].get(d,0) if was else 0)) for d,c in t_.items())
        if was is None or now_!=was[0] or held_ or full_disk[0] or used>max(1,tick*os.sysconf('SC_CLK_TCK')/100): n=0   # 1% of one core
        else: n+=1
        if was and now_!=was[0]: hit=set()
        was=now_,t_
        late_=Q.qsize()   # finished files nobody has looked at: then the main thread waits (a disk that does not answer), no compile is to blame, and it gets four times as long
        if n<(40 if late_ else 10): continue
        n=0; ws={r[1] for _,r in open_ if r[1] and not late_}-hit; x=f'NOTHING MOVES for {STILL*(4 if late_ else 1):g} s: {len(open_)} files open ({" ".join(F[m] for m,_ in open_[:3])}), no compile uses processor time'
        if ws: hit|=ws; note(x:=x+f'; {len(ws)} shared processes are ended, their files compiled alone'); print(x,file=sys.stderr,flush=True); [w.kill() for w in ws]; continue
        if not open_: note(x:=f'NOTHING MOVES for {STILL:g} s and no file is open: the builder waits for something else'); print(x,file=sys.stderr,flush=True); continue
        print(x+': STOPPED',file=sys.stderr,flush=True)
        try: note(x+': STOPPED'); live(end='stuck')
        finally: os._exit(2)   # what `lean` runs alone ends with this process
stat=lambda: [int(x) for x in open('/proc/stat').readline().split()[1:9]]
beat=[time.time(),stat(),0,None,0]   # last line: when, processor ticks, files done; the thread that syncs
def pulse():
    t=time.time(); s=stat(); d=[a-b for a,b in zip(s,beat[1])]; busy=(sum(d)-d[3]-d[4])/max(sum(d),1)*os.cpu_count(); N=json.loads(get(OUT/'now.json') or b'{}')
    note(f"{len(state)} of {len(F)} files done (+{len(state)-beat[2]}), {len(run)} run, {busy:.1f} cores busy, {avail():.0f} GB available, {N.get('left_cpu',0)/3600:.1f} processor h left, ends in about {N.get('eta',0)/3600:.1f} h, {sum(v=='error' for v in state.values())} fail, {sum(v=='needs' for v in state.values())} wait for them"+(f", {sum(v=='rests' for v in state.values())} REST ON HEADS" if up else ''))
    if not(beat[3] and beat[3].is_alive()): beat[3]=threading.Thread(target=synced,daemon=True); beat[3].start()
    beat[:3]=[t,s,len(state)]
def next_(old,stop,owing,only,skip,below,fits,same,lent,stored):   # the rule: what happens to a file. Proved in Lean (Once.lean: right, once, whole_run, complete, same_stays); check.sh compares the two on every input
    # below: the outcomes of its imports; fits, same, stored are asked only when needed
    bad=any(s!='ok' for s in below); red=any(s in('error','needs') for s in below); soft=owing and all(s in('ok','old','owed') for s in below)
    if skip: return 'skip'
    if bad and not soft and (not old or stop and red): return 'wait'
    if (soft or not bad) and fits(): return 'keep'
    if old and (bad or only) and same() or owing and lent(): return 'leave'   # an old compile counts only while something below is not in order, or for a search (OLD=try)
    if not bad and stored(): return 'take'
    return 'compile'
did={x[0]:x[1] for x in(l.split() for l in get(OUT/'did.tsv').decode().splitlines()) if len(x)==2}; DID=open(OUT/'did.tsv','a',buffering=1); needless=unlent=0   # the key of the last compile without an error
aside=[]; solo=set(); twice=set()   # large files that wait for another one; files that go to `lean` alone; files tried once more
def begin(m,bad):
    if not SHARED or m in solo or len(crashes)>4 and time.time()-crashes[-5]<3600: return start(m,bad)
    u=m in via; fl=flags(m)+(HOPT if via.get(m)=='heads' else []); stack=tuple(x.split('=')[1] for x in fl if x.startswith('--tstack=')); w=pool.get((stack,u))
    if any(not x.startswith(('-D','--tstack=')) or ',' in x for x in fl): return start(m,bad)
    if not disk_(): held.append((begin,m,bad)); return
    if w is None: w=pool[stack,u]=worker(stack,u)
    run[m]=(time.time(),w,bad,True); o=at_(UP/'lib',m) if u else obj(m); o.parent.mkdir(parents=True,exist_ok=True)
    passed_(m,fl,'worker')
    try: w.stdin.write('\t'.join([str(SRC/F[m]),m,','.join(x[2:] for x in fl if x[:2]=='-D'),str(o),str(OUT/'ilean'/(m+'.ilean')) if ILEAN and not u else ''])+'\n'); w.stdin.flush()
    except OSError: pass   # the process is gone; its last message puts the file on the normal way
def retire(w):
    for k in [k for k,x in pool.items() if x is w]: del pool[k]
    try: w.stdin.close()
    except OSError: pass
listed=[]; again=shared=0; early=False; live(force=True); STATEMS=open(OUT/'state.tsv','a',buffering=1); ALONE=open(OUT/'alone.tsv','a',buffering=1)   # why a file left the shared process
if STILL: threading.Thread(target=net,daemon=True).start()
while ready or run or aside or held:
    if time.time()-beat[0]>PULSE: pulse()
    while held and len(run)<J and disk_() and (not run or avail()>LOW): g_,*x=held.pop(0); g_(*x)
    if aside and not any(large(x) for x in run):
        for m in aside: put(m)
        aside.clear()
    while ready and len(run)<J:
        m=heapq.heappop(ready)[-1]
        bad=any(state[x]!='ok' for x in dep[m]); h,own,il=L(m,'.key'),L(m,'.own'),OUT/'ilean'/(m+'.ilean')
        fit=bool(STORE) and full[m] and not bad and all(true.get(x) for x in dep[m])
        a=next_(OLD,STOP,bool(OWED),ONLY,m in skip,[state[x] for x in dep[m]],lambda:kept(m),lambda:get(own)==mine[m] and whole(m),lambda:get(h)==key[m]+b'owed' and whole(m),lambda:fit and fetch(m))
        if a=='skip': done(m,'owed'); continue
        if a=='wait' and HEADS and all(state[x]=='ok' or x in up for x in dep[m]):   # goes on above heads; the rule itself (next_) knows nothing of them
            lift(m)
            if kept(m): lay(m); up[m]=rests_on(m); tab(m,'kept',0,up[m]); done(m,'rests'); continue   # finished before the fault below; counts again when that is mended
            if not room(m):
                if m in aside: continue
                put(m); break
            via[m]='rests'; begin(m,False); continue
        if a=='wait': rows.append((F[m],'needs',0,0,0,0)); done(m,'needs'); continue
        obj(m).parent.mkdir(parents=True,exist_ok=True)
        if a=='keep':
            if h.read_bytes()!=key[m]: sign(m,key[m])
            if not own.exists(): own.write_bytes(mine[m])
            true[m]=fit and get(L(m,'.full'))==okey[m]; exact[m]=exactly(m) and get(L(m,'.below'))==okey[m]; done(m,'ok'); continue
        if a=='leave': done(m,'old'); continue
        if a=='take': DID.write(m+'\t'+key[m].hex()+'\n'); true[m]=True; shared+=1; exact[m]=exactly(m); exact[m] and L(m,'.below').write_bytes(okey[m]); done(m,'ok'); continue
        if not room(m):
            if m in aside: continue
            put(m); break
        if did.get(m)==key[m].hex() and get(own)==mine[m]:   # the same text on the same imports was compiled already, and nobody took its note
            needless+=1
            if needless in(1,10,100) or needless%1000==0: note(f'NEEDLESS: {F[m]} is compiled again with the same key'+('' if whole(m) else ', its files are missing')+f' ({needless} in this pass)'); print(f'NEEDLESS compile of {F[m]}',file=sys.stderr,flush=True)
        if fit and addr(m).is_dir(): unlent+=1
        for p in(h,own,il,*(il.with_suffix('.'+e) for e in(*NOTES,'asked-red','beats-red')),L(m,'.full'),L(m,'.below'),L(m,'.by'),L(m,'.sum'),L(m,'.log')): p.unlink(missing_ok=True)   # so that a stopped or failed compile never leaves an old key beside a new log
        true[m]=fit
        if REUSE and not bad:
            said_[m]=judge(m)
            if REUSE=='skip' and said_[m][0]=='same' and 0 not in said_ and int(key[m].hex()[:8],16)%int(E('REUSE_PROBE') or 50): linked(m); told_(m,'skipped'); began.add(m); done(m,'ok'); continue
        began.add(m); begin(m,bad)
    if live():
        early=True; print(f'stopped early: {len(run)} open files broken off, for what waits behind {" ".join(x["file"] for x in red.values())}',file=sys.stderr)
        for r in list(run.values()): r[1].kill() if r[1] else None
        break
    if not run:
        if full_disk[0]: time.sleep(5)
        continue
    if time.time()-beat[4]>1:   # in every pass, not only when nothing ended: a busy run ends several files a second
        beat[4]=time.time()
        for w in {r[1] for r in run.values() if r[1] and time.time()-r[0]>TIMEOUT}: w.kill()   # as `timeout 1800` for a file alone; its files get their own 1800 s now
    try: m,rc,w=Q.get(timeout=min(20,max(1,TIMEOUT/4)))
    except queue.Empty: continue
    if stopnow(): memowrong()
    if m is None:   # a shared process has ended; what it still had goes the normal way
        lost=[x for x,r in run.items() if r[1] is w]; crashes+=[time.time()]*bool(lost); retire(w)
        if lost: print(f'a shared process ended with {len(lost)} files open; they are compiled alone',file=sys.stderr)
        for x in lost: run.pop(x); solo.add(x); start(x,False) if x in via else put(x)   # through the door again, so that they do not all start at once
        if lost: note(f'a shared process ended with {len(lost)} files open')
        continue
    if m not in run or run[m][1] is not w: continue
    if w and WATCH:
        with saw: seen_=saw.wait_for(lambda: stopnow() or (id(w),re.sub('[«»]','',m)) in watched,float(E('WATCH_WAIT') or 60)); watched.discard((id(w),re.sub('[«»]','',m)))
        if stopnow(): memowrong()
        if not seen_: rc=['not watched',0,0,0,json.dumps('no word of the watch: once more alone')]
        elif (k:=[x for x in wrong if re.sub('[«»]','',x[0])==m and x not in listed]):   # under MEMO_STOP: listed, thrown away, once more without the memory
            listed.extend(k); note(f'MEMO: {F[m]}: another answer, compiled alone; {before_+sum(x[2] for x in wrong)} so far, MEMO_STOP={MSTOP}'); rc=['odd',0,0,0,json.dumps('the memory gave another answer: once more without it')]
            solid(odd,get(odd).decode()+''.join(f'{F[m]}\t{x[2]}\t{x[1]}\n' for x in k))   # MEMO_STOP counts them after a cut, too
    t,_,bad,named=run.pop(m); met=threads.pop(m,None)
    if w:
        if rc[0]=='ok' and ASKED and m not in via and not (OUT/'ilean'/(m+'.asked')).exists(): rc=['no notes',0,0,0,json.dumps('no notes of the names Lean asked for: once more alone')]
        if rc[0]!='ok':
            ALONE.write(F[m]+'\t'+json.loads(rc[4]).replace('\n',' ')+'\n')
            for p in (obj(m),OUT/'ilean'/(m+'.ilean'),*(OUT/'ilean'/(m+e) for e in('.'+e for e in NOTES))) if m not in via else (): p.unlink(missing_ok=True)
            start(m,bad); continue
        if not re.fullmatch('[0-9]+',rc[2]): sys.exit(f'the shared process cannot read its own memory: {rc[2]}')
        STATEMS.write(f'{F[m]}\t{rc[3]}\t{rc[2]}\n'); logof(m).write_text(json.loads(rc[4])+f'USAGE {float(rc[1]):.1f} {rc[2]}\nSHARED\n'); byshared+=1
        size[w]=int(rc[2])
        if size[w]>MB: retire(w)
        rc=0
    if not rc and ILEAN and m not in via and not tailed(OUT/'ilean'/(m+'.ilean')):
        rc='a cut .ilean'; x=f'the .ilean of {F[m]} is cut: is the disk full? No result is made of it'; print(x,file=sys.stderr,flush=True); note(x)
        with open(logof(m),'a') as h: h.write(x+'\n')
    if (SRC/F[m]).read_bytes()!=txt[m]: sys.exit(f'{F[m]} was changed while it was compiled: no key fits it. Stop the builder before a change, then start it again.')
    s='error' if rc else 'old' if bad else 'ok'
    if s=='error' and rc!=124 and m not in twice and ': error' not in logof(m).read_text(errors='replace'): twice.add(m); solo.add(m); note(f'{F[m]}: ended with {rc} and no message, once more'); start(m,bad) if m in via else put(m); continue
    if s=='error' and not ASYNC and met is None and named and flags(m).count('-DElab.async=false')==1 and (x:=limit(logof(m).read_text(errors='replace'))): threads[m]=x; start(m,bad,named); continue   # the limit may come from Elab.async=false alone: Lean's own setting decides
    if met is not None:
        note(f"{F[m]}: a limit with Elab.async=false, "+('right' if s!='error' else 'an error, too,')+' without it'+(' (its heads)' if via.get(m)=='heads' else ''))
        if s!='error':
            ALONE.write(f'{F[m]}\tasync: right only without Elab.async=false, with it: {met}\n')
            if m not in via: [(OUT/'ilean'/(m+e)).unlink(missing_ok=True) for e in('.asked-red','.beats-red')]   # of the first try
    if m in via: upper(m,s); continue
    if s=='error' and not named and 'maximum number of heartbeats' in (OUT/'log'/(m+'.log')).read_text(errors='replace'): again+=1; start(m,bad,True); continue
    if s=='ok': stamp(m,w,met is not None)
    if s=='ok' and true[m]: L(m,'.full').write_bytes(okey[m])
    if s=='ok' and exactly(m) and (OUT/'ilean'/(m+'.asks')).exists(): exact[m]=True; L(m,'.below').write_bytes(okey[m])
    if m in said_: compared(m,s)
    if s=='ok' or s=='old' and OWED: sign(m,key[m]+(b'owed' if s=='old' else b''))   # with this one it counts; killed before it: compiled again, after it: nothing is lost
    if s!='error': L(m,'.own').write_bytes(mine[m]); DID.write(m+'\t'+(key[m].hex() if s=='ok' or not ONLY else '-')+'\n')   # a search compiles on old imports: then nothing here was made with this key any more
    if s=='ok' and true[m]: keep(m)
    lg=(OUT/'log'/(m+'.log')).read_text(errors='replace')
    u=re.search(r'^USAGE (\S+) (\d+)$',lg,re.M); cpu,mem=(float(u[1]),int(u[2])) if u else (0,0)
    told[2]+=COST[m]; told[3].append((time.time()-t)/max(COST[m],1)); del told[3][:-300]
    rows.append((F[m],s,round(time.time()-t,1),cpu,mem,lg.count(': warning')+lg.count('"severity":"warning"')))
    if s=='error' and HEADS: fails(m); heads(m)
    else: done(m,s)
for w in list(pool.values()): retire(w)
live(end='stopped early' if early else 'done')
pulse(); beat[3].join(); norec=sum(state[m]=='ok' and not (OUT/'ilean'/(m+'.used')).exists() for m in F) if E('INDEX','0')!='0' and ILEAN else 0
unasked=sorted(F[m] for m in F if state[m]=='ok' and not (OUT/'ilean'/(m+'.asked')).exists()) if ASKED else []   # also files kept or fetched from before the recorder
if ASKED: (OUT/'unasked.lst').write_text(''.join(f+'\n' for f in unasked))
if unasked: print(f'!! {len(unasked)} files have NO NOTES of the names Lean asked for: {OUT}/unasked.lst; no deletion may count them as safe',file=sys.stderr)
if E('BEATS')=='1':   # looked up on disk: also a record that could not be written
    unbeaten=sorted(F[m] for m in F if state[m]=='ok' and not beaten(OUT/'ilean'/(m+'.beats'))); (OUT/'beats.none').write_text(''.join(f+'\n' for f in unbeaten))
    if unbeaten: print(f'!! {len(unbeaten)} files have NO RECORD of heartbeats, or a cut one: {OUT}/beats.none; hot.sh does not look at them',file=sys.stderr)
c=collections.Counter(state.values()); ok=[r for r in rows if r[2]]
if STORE and ok:
    with open(STORE/'times.tsv','a') as h: h.writelines('\t'.join(map(str,r))+'\n' for r in ok if r[1]!='error')
resting=c['rests']; NOTGREEN=f'NOT GREEN: {resting} files rest on heads of {sum(state[m]=="error" for m in up)} failed files, none of them counts; ' if up else ''
if OFF:   # looked up on disk once more, all of it
    lack=[m for m in F if state.get(m)!='ok' or not kept(m)]; moved='' if sums()==(COMP,PACK) else 'compiler or packages were changed during the run; '
    NOTGREEN=f'NOT GREEN: {moved}{len(lack)} of {len(F)} files have no official result{", the first: "+F[lack[0]] if lack else ""}; ' if lack or moved else f'OFFICIAL GREEN: all {len(F)} files of the list, compiler {COMP}, packages {PACK}; '; OFFBAD=bool(lack or moved)
if again_: note(x:='after the last run with heads: '+', '.join(f'{k} {a} then, {s} now'+('' if e else ' (something below changed too)') for (a,s,e),k in sorted(again_.items()))); print(x,file=sys.stderr,flush=True)
if HEADS: (OUT/'heads/end').write_text(NOTGREEN or 'no file rests on heads')
print(NOTGREEN+str(dict(c)),f'of {len(F)}; compiled now {len(ok)}, wall {time.time()-t0:.0f} s, cpu {sum(r[3] for r in ok):.0f} s, slowest {max([r[2] for r in ok],default=0)} s, most memory {max([r[4] for r in ok],default=0)} MB'+(f', {again} tried again with the module name' if again else '')+(f', {shared} from the store' if shared else '')+(f', {byshared} in a shared process' if byshared else '')+(f', {norec} without a record' if norec else '')+(f', held back {tight[2]} times' if tight[2] else '')+(f', NEEDLESS {needless}' if needless else '')+(f', {twin[1]} of {twin[0]} with ANOTHER RESULT than the store has for the same key' if twin[0] else '')+(f', {unlent} compiled though the store has them (no record)' if unlent else '')+(f', STOPPED EARLY, {len(F)-len(state)} files not looked at' if early else ''))
if not ONLY and not OWED and (began-SAID or not early and not {'error','needs'}&set(state.values()) and SAID-began):   # an equation that must hold (Big.lean: forecast)
    note(x:=f'FORECAST WRONG: {len(SAID)} said, {len(began)} compiled; not said: {" ".join(sorted(began-SAID)[:5])}; said and not compiled: {" ".join(sorted(SAID-began)[:5])}'); print(x,file=sys.stderr,flush=True)
if early: sys.stdout.flush(); os._exit(2)   # what `lean` runs alone ends with this process (--die-with-parent)
END[0]=int(bool({state.get(m) for m in F}-set(GOOD) or OFF and OFFBAD)); sys.exit(END[0])   # a caller that looks at nothing else must not take a failed file for a success

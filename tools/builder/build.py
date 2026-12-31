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
EARLY=1: stops before the end when a file that fails keeps so much waiting that mending it now is quicker by the clock; ASIDE: files (one per line) that are known to fail and do not count for that.
ASKED=1, with ILEAN=1: every compile also writes OUT/ilean/MODULE.asked: the names of imported gln files Lean asked for, an empty line, the namespaces; a file with an error MODULE.asked-red (asked.c). No key knows of it.
INDEX=1, with ILEAN=1: a file compiled in the shared process also gets OUT/ilean/MODULE.used: line, kind, names (s used by simp, t tried by it, i instances tried, u unfolded, k unfolded by the kernel, x could not be unfolded, n notations and macros). No key knows of it; a file compiled alone or from the store may have none. INDEX=2: a file of the store without that record is not taken, it is compiled.
LOW_GB (10): no new compile starts while less memory is available, except when nothing runs; then the shared process, if it holds more than 3 GB, takes no more files either, so that its memory comes back. Files known to need over BIG_MB (8000) never run two at once. TIMES: further tables like times.tsv for that and for the order (times_all.py). OUT/build.log: a line every PULSE (600) seconds and when it holds back. TIMEOUT (1800): seconds by the clock for one file.
DRY=1: only says what is finished, what would be compiled and why, and ends; writes only OUT/start.tsv, OUT/lock and empty folders. With SRC = a planned text: what the change would cost now ("wait" or "go").
MISSING_MAX: a start is refused when more files than this are neither compiled in OUT nor in the store; they are listed in OUT/missing.txt.
After a restart of the machine (boot_id) what was compiled after the last time everything was on disk (OUT/synced, every PULSE seconds) is compiled again. A file that ends without any message (killed) is tried once more."""
import fcntl,sys,os,re,json,shutil,runpy,tomllib,subprocess,threading,queue,time,hashlib,pathlib,heapq,collections
SRC,OUT=(pathlib.Path(x).resolve() for x in sys.argv[1:3]); J=int(sys.argv[4]) if len(sys.argv)>4 else 9
files=[l.strip() for l in open(sys.argv[3]) if l.strip()]; mod=lambda f:f[:-5].replace('/','.'); F={mod(f):f for f in files}
libs=tomllib.load(open(os.environ.get('LAKEFILE') or SRC/'lakefile.toml','rb')).get('lean_lib',[]); root={r:l for l in libs for r in l.get('roots',[l['name']])}
able={}   # which libraries name this file or folder in `globs` (all of gln's are plain names)
for i,l in enumerate(libs):
    for x in l.get('globs',l.get('roots',[l['name']])): able.setdefault(x,[]).append(i)
LIMIT=('-DmaxHeartbeats=','-DsynthInstance.max','-Dlinter.','--tstack=')
def facing(m):   # the options that count for the files above: limits and linters change no result, so with only these other than by the old rule, what stands above stays compiled
    a,b=flags(m),flags(m,True); return b if [x for x in a if not x.startswith(LIMIT)]==[x for x in b if not x.startswith(LIMIT)] else a
EXTRA=os.environ.get('EXTRA','').split()+(['--json','-Dtactic.simp.trace=true'] if os.environ.get('TRACE') else [])
ILEAN=bool(os.environ.get('ILEAN')); OLD=bool(os.environ.get('OLD')); ONLY=os.environ.get('OLD')=='try'; STOP=bool(os.environ.get('STOP')); OWED=os.environ.get('OWED'); LINT=bool(os.environ.get('LINT'))   # LINT=1: leave out the lakefile's `linter.all=false`, so that such files give warnings too
def flags(m,old=False): return [x for x in flags0(m,old) if not(LINT and x.startswith('-D') and x.endswith('linter.all=false'))]+EXTRA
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
for d in('lib','log','ilean'): (OUT/d).mkdir(parents=True,exist_ok=True)
DRY=os.environ.get('DRY')=='1'; LOCK=open(OUT/'lock','a')   # free again when this process ends, however it ends
try: DRY or fcntl.lockf(LOCK,fcntl.LOCK_EX|fcntl.LOCK_NB)
except OSError: sys.exit(f'another builder works in {OUT}: two at once can leave a false note (survivor_breaks in Big.lean)')
MARK=OUT/'lib/.named'
if not MARK.exists() and next((OUT/'lib').rglob('*.olean'),None) is None: MARK.touch()
NAMED=MARK.exists(); STORE=pathlib.Path(os.environ.get('STORE','')) if NAMED and os.environ.get('STORE')!='' else None
if STORE and not STORE.is_dir(): STORE=None
for x in os.environ.get('MORE_LIB','').split():
    if (pathlib.Path(x)/'.named').exists()!=NAMED: sys.exit(f'{x} and {OUT}: one has module names, the other has not. Make the older one anew.')
if not NAMED: print('old folder without module names, goes on that way: '+str(OUT),file=sys.stderr)
dep={}; txt={}; imp={}
for m,f in F.items():
    b=(SRC/f).read_bytes(); txt[m]=b
    imp[m]=re.findall(r'^(?:public )?(?:meta )?import (?:all )?(\S+)',b.decode(),re.M); dep[m]=[x for x in imp[m] if x in F]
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
order=[m for m in F if n[m]==0]; left=dict(n)
for m in order:   # imports first; the keys of all files
    fl=' '.join(flags(m)).encode(); ff=' '.join(facing(m)).encode(); ds=sorted(set(dep[m])); fd=b''.join(fkey[x] for x in ds)
    key[m]=H(b'3' if NAMED else b'2',txt[m],fl,fd); fkey[m]=H(face(txt[m].decode()).encode(),ff,fd); below=b''.join(fo[x] for x in ds); okey[m]=H(txt[m],fl,below); fo[m]=H(txt[m],ff,below); mine[m]=H(b'own3' if NAMED else b'own',txt[m],fl)
    for y in rev[m]:
        left[y]-=1
        if left[y]==0: order.append(y)
get=lambda p: p.read_bytes() if p.exists() else b''
E=os.environ.get; LOW=float(E('LOW_GB') or 10); BIG=int(E('BIG_MB') or 8000); PULSE=float(E('PULSE') or 600); TIMEOUT=int(E('TIMEOUT') or 1800)
BOOT=E('BOOT_ID') or open('/proc/sys/kernel/random/boot_id').read().strip()   # BOOT_ID: for the test
def note(s):
    with open(OUT/'build.log','a') as h: h.write(time.strftime('%d.%m. %H:%M:%S ',time.gmtime())+s+'\n')
def synced():   # everything written before `t` is on disk; only then the mark says so
    t=time.time(); os.sync()
    with open(OUT/'synced.new','w') as h: h.write(f'{BOOT} {t}'); h.flush(); os.fsync(h.fileno())
    os.replace(OUT/'synced.new',OUT/'synced')
was=get(OUT/'synced').decode().split()
if was and was[0]!=BOOT and not DRY:   # the machine was restarted: a key can be on disk and its compiled file not
    late_=[p for p in (OUT/'log').glob('*.key') if p.stat().st_mtime>float(was[1])-1]; gone=0
    for p in late_:
        for e in('.key','.own','.full'): p.with_name(p.name[:-4]+e).unlink(missing_ok=True)
    if STORE:
        for a in STORE.glob('??'):
            for d in a.iterdir():
                if d.stat().st_ctime>float(was[1])-1: shutil.rmtree(d,ignore_errors=True); gone+=1
    note(f'the machine was restarted: {len(late_)} files compiled after the last sync are compiled again, {gone} left the store')
if not DRY and (not was or was[0]!=BOOT): synced()
now_=repr(dict(LEANV=V,LINT=LINT,EXTRA=EXTRA)); last=get(OUT/'with').decode()   # what the options of every file, so every key, are made with; whoever asks what fits must set the same
if DRY and last and last!=now_: sys.exit(f'DRY: other switches than the run in {OUT}, so the answer would be about other keys: {now_}, there {last}')
if last and last!=now_: note(f'OTHER SWITCHES than last time: {now_}, before {last}'); print(f'{OUT}: other switches than last time, so files with changed options are compiled again: {now_}, before {last}',file=sys.stderr,flush=True)
if last!=now_ and not DRY: (OUT/'with').write_text(now_)
obj=lambda m: OUT/'lib'/(m.replace('.','/')+'.olean')
whole=lambda m: obj(m).exists() and (not ILEAN or (OUT/'ilean'/(m+'.ilean')).exists())
kept=lambda m: whole(m) and get(L(m,'.key')) in((key[m],) if NAMED else (key[m],okey[m]))   # okey: the first form of the key, over the whole text of all imports
if STORE:   # address: everything the compile depends on, also the packages and the compiler
    s=[os.stat(shutil.which(LEAN)),*map(os.stat,MATHLIB)]; base=repr((1,V,ILEAN,[(x.st_size,x.st_mtime_ns) for x in s])).encode()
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
        if E('INDEX')=='2' and ILEAN and not any(p.name=='used' for p in ps): return False
        if not any(p.name=='olean' for p in ps) or any(p.name not in('log','used','asked') and not p.stat().st_size for p in ps): return False
        obj(m).parent.mkdir(parents=True,exist_ok=True)
        for e in('.key','.own','.full'): L(m,e).unlink(missing_ok=True)   # first: broken off below, the old note would speak for the new file
        for e in('used','asked','asked-red'): (OUT/'ilean'/(m+'.'+e)).unlink(missing_ok=True)   # the store may have none: then those of the old compile would lie beside the new file
        for p in ps:
            to=L(m,'.log') if p.name=='log' else OUT/'ilean'/(m+'.'+p.name) if p.name in('ilean','used','asked') else obj(m).with_name(m.split('.')[-1]+'.'+p.name); q=to.with_name(to.name+'.new'); q.unlink(missing_ok=True)
            shutil.copyfile(p,q) if p.name=='log' else os.link(p,q); to.unlink(missing_ok=True); q.rename(to)
    except OSError: return False
    L(m,'.full').write_bytes(okey[m]); L(m,'.key').write_bytes(key[m]); L(m,'.own').write_bytes(mine[m]); return True
def keep(m):   # a folder of its own first, then renamed: another build sees all of it or nothing
    d=addr(m); q=STORE/'tmp'/f'{os.getpid()}.{m}'
    if d.exists():
        for e in('used','asked'):
            u=OUT/'ilean'/(m+'.'+e)
            try: ILEAN and u.exists() and not (d/e).exists() and os.link(u,d/e)
            except OSError: pass
        return
    try:
        q.mkdir(parents=True); d.parent.mkdir(exist_ok=True); shutil.copyfile(L(m,'.log'),q/'log')
        for p in [*obj(m).parent.glob(m.split('.')[-1]+'.olean*'),*([x for x in(OUT/'ilean'/(m+'.ilean'),OUT/'ilean'/(m+'.used'),OUT/'ilean'/(m+'.asked')) if x.exists()] if ILEAN else [])]: os.link(p,q/(p.name[len(m.split('.')[-1])+1:] if p.parent!=OUT/'ilean' else p.name[len(m)+1:])); p.chmod(0o444)
        q.rename(d)
    except OSError: shutil.rmtree(q,ignore_errors=True)
def plan():   # the one definition of finished is `kept`. What a pass without failures compiles, exactly (Big.lean: forecast), and why
    why={}; pure={}
    for m in order:
        pure[m]=bool(STORE) and full[m] and all(pure[x] for x in dep[m]); k=get(L(m,'.key'))
        if kept(m): why[m]='finished'; pure[m]=pure[m] and get(L(m,'.full'))==okey[m]
        elif pure[m] and addr(m).is_dir() and lends(m): why[m]='from the store'
        else: why[m]='never compiled without error' if not k else 'its files are missing' if not whole(m) else 'its own text or options changed' if get(L(m,'.own'))!=mine[m] else 'what it imports changed'
    return why
def lends(m):   # what `fetch` asks before it takes something
    ps=[*addr(m).iterdir()]; return not(E('INDEX')=='2' and ILEAN and not any(p.name=='used' for p in ps)) and any(p.name=='olean' for p in ps) and all(p.name in('log','used','asked') or p.stat().st_size for p in ps)
T={}; MEM={}
for p in [*map(pathlib.Path,E('TIMES','').split()),*([STORE/'times.tsv'] if STORE else []),OUT/'times.tsv']:
    for l in p.open() if p.exists() else ():
        if len(x:=l.split('\t'))>4 and x[1]!='error' and float(x[3]): T[x[0]]=float(x[3]); MEM[x[0]]=min(int(x[4]) or 10**9,MEM.get(x[0],10**9))   # a shared process tells its whole memory: the least is nearest
late={}; skip={}; PLAN=plan(); SAID={m for m,w in PLAN.items() if w not in('finished','from the store')}; began=set()
h_=lambda ms:sum(T.get(F[m]) or 3+.028*txt[m].count(b'\n') for m in ms)/3600
said=f"START: {sum(w=='finished' for w in PLAN.values())} of {len(F)} files are finished ({sum(L(m,'.key').exists() for m in F)} have a key), {sum(w=='from the store' for w in PLAN.values())} come from the store, {len(SAID)} are to compile, {h_(SAID):.1f} processor h: "+'; '.join(f'{n_} {w}, {h_([m for m in SAID if PLAN[m]==w]):.1f} h' for w,n_ in collections.Counter(PLAN[m] for m in SAID).most_common())
if E('ASKED')=='1': said+=f"; {sum(w=='finished' and not (OUT/'ilean'/(m+'.asked')).exists() for m,w in PLAN.items())} finished ones have no notes and get none in this run"
said+=f'; counted with {now_}'
(OUT/'start.tsv').write_text(''.join(F[m]+'\t'+w+'\n' for m,w in PLAN.items())); print(said,file=sys.stderr,flush=True)
if DRY: sys.exit(0)
note(said)
for m in reversed(order): late[m]=(0 if kept(m) else T.get(F[m]) or 3+.028*txt[m].count(b'\n'))+max((late[y] for y in rev[m]),default=0)
if OWED:
    old={str(p.relative_to(OWED))[:-5].replace('/','.'):p.read_text() for p in pathlib.Path(OWED).rglob('*.lean')}; IM=lambda D:{m:re.findall(r'^(?:public )?(?:meta )?import (?:all )?(\S+)',x,re.M) for m,x in D.items()}
    new={m:b.decode() for m,b in txt.items()}; why,_=runpy.run_path(str(pathlib.Path(__file__).with_name('owed.py')))['owed']({m:x for m,x in old.items() if m in F or not (SRC/(m.replace('.','/')+'.lean')).exists()},new,IM(old),IM(new),lambda x:x in old or x in new,face)
    skip={m for m,w in why.items() if m in old and not kept(m) and (w=='' or w=='needed' and whole(m) and get(L(m,'.own'))==mine[m])}   # needed below, but there is an older compile of the same text
    (OUT/'owed.txt').write_text(''.join(F[m]+'\n' for m in sorted(skip)))
COST={m:0 if kept(m) else T.get(F[m]) or 3+.028*txt[m].count(b'\n') for m in order}; EARLY=bool(os.environ.get('EARLY')); ASIDE=set(os.environ.get('ASIDE','').split('\n')); told=[0,0,0.,[]]; red={}
def behind(ms):   # everything above these files, and the longest chain in it
    seen=set(); todo=list(ms)
    while todo:
        for y in rev[todo.pop()]:
            if y not in seen: seen.add(y); todo.append(y)
    return seen
def fails(m):
    lg=(OUT/'log'/(m+'.log')).read_text(errors='replace'); x=re.search(r'\.lean:(\d+):\d+: error[^:]*: ((?:.|\n){0,400})',lg); b=behind([m])
    red[m]=dict(file=F[m],line=int(x[1]) if x else 0,message=' '.join((x[2] if x else lg[-300:] or 'no message').split())[:300],behind=len(b),cpu=round(sum(COST[y] for y in b)),chain=round(max((late[y] for y in rev[m]),default=0)))
def live(end=None,force=False):   # returns True: better stop now
    t=time.time()
    if not force and end is None and t-told[0]<20: return
    told[0]=t; ds=told[3]; stretch=sorted(ds)[len(ds)//2] if len(ds)>20 else 1.; wall=t-t0; rest=[m for m in F if m not in state]
    wait=behind([m for m in red if F[m] not in ASIDE]); W=C=0
    if wait: W=sum(COST[y] for y in wait if y not in state or state[y]=='needs'); C=max((late[y] for m in red if F[m] not in ASIDE for y in rev[m]),default=0)
    R=sum(COST[m] for m in rest if m not in wait); chain=max((late[m] for m in rest if m not in wait),default=0); speed=told[2]/wall if wall>600 and told[2]>600 else .7*J; el=sum(t-r[0] for r in run.values())
    q=OUT/'now.json.new'; q.write_text(json.dumps(dict(pid=os.getpid(),since=t0,at=t,moved=told[1] or t0,of=len(F),done=len(state),compiled=sum(1 for r in rows if r[2]),jobs=J,left_files=sum(1 for m in rest if COST[m]),left_cpu=round(R),chain=round(chain),eta=round(max(R/speed,chain*min(max(stretch,1),6))),stretch=round(stretch,2),waiting_cpu=round(W),open={F[m]:[r[0],round(COST[m])] for m,r in run.items()},failing=list(red.values()),end=end))); q.rename(OUT/'now.json')
    if EARLY and W and end is None and rest:   # by the clock: first the rest, then what waits; or both side by side. It costs what is open now and a new start.
        gain=R/speed+max(W/speed,C)-max((R+W)/speed,C); return gain>2*(300+el/J)
GOOD=('ok','owed','old') if OWED else ('ok',); ready=[]
put=lambda m: heapq.heappush(ready,(-late[m],m))
for m in F: n[m] or put(m)
class Rows(list):   # every row is on disk at once, so a stopped night run loses nothing
    h=open(OUT/'times.tsv','a',buffering=1)
    def append(self,r):
        super().append(r); self.h.write('\t'.join(map(str,r))+'\n')
        if os.environ.get('LIVE'): print('@@',r[0],r[1],sep='\t',flush=True)   # `auto` says at once what fails
rows=Rows()
def done(m,s):
    state[m]=s; told[1]=time.time()
    if s=='error': fails(m)
    for y in rev[m]:
        n[y]-=1
        if n[y]==0: put(y)
ASKED=E('ASKED')=='1' and ILEAN and V=='434'
if ASKED and not pathlib.Path(__file__).resolve().with_name('asked.so').exists(): sys.exit('START REFUSED: ASKED=1, but there is no asked.so beside build.py')   # `lean` would only warn and write no notes
ask=lambda red=False: ['env','LD_PRELOAD='+str(pathlib.Path(__file__).resolve().with_name('asked.so')),'ASKED='+str(OUT/'ilean'),*(['ASKED_RED=1'] if red else [])] if ASKED else []
def start(m,bad,named=NAMED):
    # named: with the module's real name. Without it a proof costs up to 1% more heartbeats; so in an old folder a file that fails at the limit is tried once more with it.
    o=obj(m); il=OUT/'ilean'/(m+'.ilean'); fl=flags(m)+([f'--root={SRC}'] if named else [])
    c=['bwrap','--unshare-net','--unshare-pid','--die-with-parent','--ro-bind','/','/','--dev','/dev','--proc','/proc',*HIDE,'--bind',str(OUT/'lib'),str(OUT/'lib'),'--bind',str(OUT/'ilean'),str(OUT/'ilean'),'--chdir','/',
       '--setenv','LEAN_PATH',path,'nice','-n','19','python3','-I','-c',W,'timeout',str(TIMEOUT),*ask(True),LEAN,*fl,'-o',str(o),*(['-i',str(il)] if ILEAN else []),str(SRC/F[m])]
    p=subprocess.Popen(c,stdout=open(OUT/'log'/(m+'.log'),'w'),stderr=subprocess.STDOUT); run[m]=(time.time(),None,bad,named)
    threading.Thread(target=lambda:Q.put((m,p.wait(),None)),daemon=True).start()
Q=queue.Queue(); HERE=pathlib.Path(__file__).resolve().parent; MB=int(os.environ.get('SHARED_MB','12000')); pool={}; crashes=[]; byshared=0; TC=str(pathlib.Path(LEAN).parent.parent)
SHARED=os.environ.get('SHARED')!='0' and NAMED and not EXTRA and bool(MATHLIB) and sum(not kept(m) for m in F)>2
if SHARED and not (HERE/'worker').exists(): SHARED=False; print(f'no {HERE}/worker: every file is compiled alone',file=sys.stderr)
def worker(stack):   # one process per stack size (--tstack); started here, in the main thread: --die-with-parent looks at the thread
    c=['bwrap','--unshare-net','--unshare-pid','--die-with-parent','--ro-bind','/','/','--dev','/dev','--proc','/proc',*HIDE,'--bind',str(OUT/'lib'),str(OUT/'lib'),'--bind',str(OUT/'ilean'),str(OUT/'ilean'),'--chdir','/',
       '--setenv','INDEX','0' if E('INDEX','0') in('','0') else '1','--setenv','LEAN_PATH',path,'--setenv','LD_LIBRARY_PATH',f'{TC}/lib/lean:{TC}/lib','--setenv','PATH',f"{TC}/bin:{os.environ['PATH']}",'nice','-n','19',*ask(),str(HERE/'worker'),'Mathlib',*stack]
    w=subprocess.Popen(c,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=open(OUT/'shared.err','a'),text=True)
    def read():
        for l in w.stdout:
            if l.startswith('@@\t'): x=l.rstrip('\n').split('\t'); Q.put((x[1],x[2:],w))
        w.wait(); Q.put((None,None,w))
    threading.Thread(target=read,daemon=True).start(); return w
def avail():
    with open('/proc/meminfo') as h: return next(int(l.split()[1])/2**20 for l in h if l.startswith('MemAvailable'))
large=lambda m: BIG<MEM.get(F[m],0)<10**9
size={}; tight=[0.,0.,0]   # RssAnon of a shared process at its last file; since when it holds back, last line about it, how often
def room(m):   # may this file start now?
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
stat=lambda: [int(x) for x in open('/proc/stat').readline().split()[1:9]]
beat=[time.time(),stat(),0,None]   # last line: when, processor ticks, files done; the thread that syncs
def pulse():
    t=time.time(); s=stat(); d=[a-b for a,b in zip(s,beat[1])]; busy=(sum(d)-d[3]-d[4])/max(sum(d),1)*os.cpu_count(); N=json.loads(get(OUT/'now.json') or b'{}')
    note(f"{len(state)} of {len(F)} files done (+{len(state)-beat[2]}), {len(run)} run, {busy:.1f} cores busy, {avail():.0f} GB available, {N.get('left_cpu',0)/3600:.1f} processor h left, ends in about {N.get('eta',0)/3600:.1f} h, {sum(v=='error' for v in state.values())} fail, {sum(v=='needs' for v in state.values())} wait for them")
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
    fl=flags(m); stack=tuple(x.split('=')[1] for x in fl if x.startswith('--tstack=')); w=pool.get(stack)
    if any(not x.startswith(('-D','--tstack=')) or ',' in x for x in fl): return start(m,bad)
    if w is None: w=pool[stack]=worker(stack)
    run[m]=(time.time(),w,bad,True)
    try: w.stdin.write('\t'.join([str(SRC/F[m]),m,','.join(x[2:] for x in fl if x[:2]=='-D'),str(obj(m)),str(OUT/'ilean'/(m+'.ilean')) if ILEAN else ''])+'\n'); w.stdin.flush()
    except OSError: pass   # the process is gone; its last message puts the file on the normal way
def retire(w):
    for k in [k for k,x in pool.items() if x is w]: del pool[k]
    try: w.stdin.close()
    except OSError: pass
again=shared=0; early=False; live(force=True); ALONE=open(OUT/'alone.tsv','a',buffering=1)   # why a file left the shared process
while ready or run or aside:
    if time.time()-beat[0]>PULSE: pulse()
    if aside and not any(large(x) for x in run):
        for m in aside: put(m)
        aside.clear()
    while ready and len(run)<J:
        _,m=heapq.heappop(ready)
        bad=any(state[x]!='ok' for x in dep[m]); h,own,il=L(m,'.key'),L(m,'.own'),OUT/'ilean'/(m+'.ilean')
        fit=bool(STORE) and full[m] and not bad and all(true.get(x) for x in dep[m])
        a=next_(OLD,STOP,bool(OWED),ONLY,m in skip,[state[x] for x in dep[m]],lambda:kept(m),lambda:get(own)==mine[m] and whole(m),lambda:get(h)==key[m]+b'owed' and whole(m),lambda:fit and fetch(m))
        if a=='skip': done(m,'owed'); continue
        if a=='wait': rows.append((F[m],'needs',0,0,0,0)); done(m,'needs'); continue
        obj(m).parent.mkdir(parents=True,exist_ok=True)
        if a=='keep':
            if h.read_bytes()!=key[m]: h.write_bytes(key[m])
            if not own.exists(): own.write_bytes(mine[m])
            true[m]=fit and get(L(m,'.full'))==okey[m]; done(m,'ok'); continue
        if a=='leave': done(m,'old'); continue
        if a=='take': DID.write(m+'\t'+key[m].hex()+'\n'); true[m]=True; shared+=1; done(m,'ok'); continue
        if not room(m):
            if m in aside: continue
            put(m); break
        if did.get(m)==key[m].hex() and get(own)==mine[m]:   # the same text on the same imports was compiled already, and nobody took its note
            needless+=1
            if needless in(1,10,100) or needless%1000==0: note(f'NEEDLESS: {F[m]} is compiled again with the same key'+('' if whole(m) else ', its files are missing')+f' ({needless} in this pass)'); print(f'NEEDLESS compile of {F[m]}',file=sys.stderr,flush=True)
        if fit and addr(m).is_dir(): unlent+=1
        for p in(h,own,il,il.with_suffix('.used'),il.with_suffix('.asked'),il.with_suffix('.asked-red'),L(m,'.full'),L(m,'.log')): p.unlink(missing_ok=True)   # so that a stopped or failed compile never leaves an old key beside a new log
        true[m]=fit; began.add(m); begin(m,bad)
    if live():
        early=True; print(f'stopped early: {len(run)} open files broken off, for what waits behind {" ".join(x["file"] for x in red.values())}',file=sys.stderr)
        for r in list(run.values()): r[1].kill() if r[1] else None
        break
    if not run: continue
    try: m,rc,w=Q.get(timeout=20)
    except queue.Empty:
        for w in {r[1] for r in run.values() if r[1] and time.time()-r[0]>TIMEOUT}: w.kill()   # as `timeout 1800` for a file alone; its files get their own 1800 s now
        continue
    if m is None:   # a shared process has ended; what it still had goes the normal way
        lost=[x for x,r in run.items() if r[1] is w]; crashes+=[time.time()]*bool(lost); retire(w)
        if lost: print(f'a shared process ended with {len(lost)} files open; they are compiled alone',file=sys.stderr)
        for x in lost: run.pop(x); solo.add(x); put(x)   # through the door again, so that they do not all start at once
        if lost: note(f'a shared process ended with {len(lost)} files open')
        continue
    if m not in run or run[m][1] is not w: continue
    t,_,bad,named=run.pop(m)
    if w:
        if rc[0]=='ok' and ASKED and not (OUT/'ilean'/(m+'.asked')).exists(): rc=['no notes',0,0,0,json.dumps('no notes of the names Lean asked for: once more alone')]
        if rc[0]!='ok': ALONE.write(F[m]+'\t'+json.loads(rc[4]).replace('\n',' ')+'\n'); start(m,bad); continue
        L(m,'.log').write_text(json.loads(rc[4])+f'USAGE {float(rc[1]):.1f} {rc[2]}\nSHARED\n'); byshared+=1
        size[w]=int(rc[2])
        if size[w]>MB: retire(w)
        rc=0
    if (SRC/F[m]).read_bytes()!=txt[m]: sys.exit(f'{F[m]} was changed while it was compiled: no key fits it. Stop the builder before a change, then start it again.')
    s='error' if rc else 'old' if bad else 'ok'
    if s=='error' and rc!=124 and m not in twice and ': error' not in (OUT/'log'/(m+'.log')).read_text(errors='replace'): twice.add(m); solo.add(m); note(f'{F[m]}: ended with {rc} and no message, once more'); put(m); continue
    if s=='error' and not named and 'maximum number of heartbeats' in (OUT/'log'/(m+'.log')).read_text(errors='replace'): again+=1; start(m,bad,True); continue
    if s=='ok' and true[m]: L(m,'.full').write_bytes(okey[m])
    if s=='ok' or s=='old' and OWED: L(m,'.key').write_bytes(key[m]+(b'owed' if s=='old' else b''))   # with this one it counts; killed before it: compiled again, after it: nothing is lost
    if s!='error': L(m,'.own').write_bytes(mine[m]); DID.write(m+'\t'+(key[m].hex() if s=='ok' or not ONLY else '-')+'\n')   # a search compiles on old imports: then nothing here was made with this key any more
    if s=='ok' and true[m]: keep(m)
    lg=(OUT/'log'/(m+'.log')).read_text(errors='replace')
    u=re.search(r'^USAGE (\S+) (\d+)$',lg,re.M); cpu,mem=(float(u[1]),int(u[2])) if u else (0,0)
    told[2]+=COST[m]; told[3].append((time.time()-t)/max(COST[m],1)); del told[3][:-300]
    rows.append((F[m],s,round(time.time()-t,1),cpu,mem,lg.count(': warning')+lg.count('"severity":"warning"'))); done(m,s)
for w in list(pool.values()): retire(w)
live(end='stopped early' if early else 'done')
pulse(); beat[3].join(); norec=sum(state[m]=='ok' and not (OUT/'ilean'/(m+'.used')).exists() for m in F) if E('INDEX','0')!='0' and ILEAN else 0
unasked=sorted(F[m] for m in F if state[m]=='ok' and not (OUT/'ilean'/(m+'.asked')).exists()) if ASKED else []   # also files kept or fetched from before the recorder
if ASKED: (OUT/'unasked.lst').write_text(''.join(f+'\n' for f in unasked))
if unasked: print(f'!! {len(unasked)} files have NO NOTES of the names Lean asked for: {OUT}/unasked.lst; no deletion may count them as safe',file=sys.stderr)
c=collections.Counter(state.values()); ok=[r for r in rows if r[2]]
if STORE and ok:
    with open(STORE/'times.tsv','a') as h: h.writelines('\t'.join(map(str,r))+'\n' for r in ok if r[1]!='error')
print(dict(c),f'of {len(F)}; compiled now {len(ok)}, wall {time.time()-t0:.0f} s, cpu {sum(r[3] for r in ok):.0f} s, slowest {max([r[2] for r in ok],default=0)} s, most memory {max([r[4] for r in ok],default=0)} MB'+(f', {again} tried again with the module name' if again else '')+(f', {shared} from the store' if shared else '')+(f', {byshared} in a shared process' if byshared else '')+(f', {norec} without a record' if norec else '')+(f', held back {tight[2]} times' if tight[2] else '')+(f', NEEDLESS {needless}' if needless else '')+(f', {unlent} compiled though the store has them (no record)' if unlent else '')+(f', STOPPED EARLY, {len(F)-len(state)} files not looked at' if early else ''))
if not ONLY and not OWED and (began-SAID or not early and not {'error','needs'}&set(state.values()) and SAID-began):   # an equation that must hold (Big.lean: forecast)
    note(x:=f'FORECAST WRONG: {len(SAID)} said, {len(began)} compiled; not said: {" ".join(sorted(began-SAID)[:5])}; said and not compiled: {" ".join(sorted(SAID-began)[:5])}'); print(x,file=sys.stderr,flush=True)
if early: sys.stdout.flush(); os._exit(0)   # what `lean` runs alone ends with this process (--die-with-parent)

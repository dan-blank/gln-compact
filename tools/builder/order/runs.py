"""runs.py BUILD.PY N [seed]: the real build.py, with a fake `lean` inside this process, on N random histories (graphs, edits, put-backs, faults, searches, kills, store).
Compared: with Lean's model (./run runs) every outcome and what was compiled; and by itself: `ok` means compiled from the present text and imports, and how often.
Not run here: the shared process, INDEX, OWED, the memory rules, a restart of the machine."""
import sys,os,io,re,ast,atexit,json,random,shutil,subprocess,contextlib,pathlib,tempfile,itertools
atexit.register=lambda f,*a,**k:f   # the builder's own end is not the end of this process; its code is read from END
B,N=os.path.abspath(sys.argv[1]),int(sys.argv[2]); rnd=random.Random(int((sys.argv+['7'])[3])); HERE=pathlib.Path(__file__).resolve().parent; os.chdir(HERE)
code=open(B).read(); had='def next_(' in code
code=code.replace('os.sync()','None'); assert code.count('COMP,PACK=sums()')==1; code=code.replace('COMP,PACK=sums()',"COMP,PACK='c','p'"); C=compile(code,B,'exec')   # who made a result has its own suite, traps-stamp.sh; reading the libraries at each start would take hours here
class Kill(BaseException): pass
face=lambda t:t//10*10
def text(t,imp): return ''.join(f'import F{i}\n' for i in imp)+f'def a : Nat := {t//10}\ntheorem t : True := p{t%10}\n'
kill=[0]; real=os.link
def tick():
    kill[0]-=1
    if kill[0]==0: raise Kill
def link(a,b,**k): tick(); real(a,b,**k)
class Lean:   # writes what it really read
    def __init__(s,c,stdout=None,**k):
        s.stdout=None; tick(); src=pathlib.Path(c[-1]); o=pathlib.Path(c[c.index('-o')+1]); lib=o.parent; b=src.read_text(); m=src.stem; count.append(m)
        t=int(re.search(r':= (\d+)',b)[1])*10+int(re.search(r':= p(\d)',b)[1]); imp=re.findall(r'^import (\S+)',b,re.M); below=[json.loads((lib/(i+'.olean')).read_text())['show'] for i in imp]
        s.rc=int((t//10+sum(x[0]//10 for x in below))%7==0)
        if s.rc: stdout.write(f'{src}:1:0: error: no\n')
        else:
            if '-i' in c:
                i=pathlib.Path(c[c.index('-i')+1]); i.write_text('"version":5}')
                if any(x.startswith('ASKED=') for x in c): i.with_suffix('.asked').write_text(json.dumps([t,below]))
            n=o.with_suffix('.new'); n.write_text(json.dumps({'made':[t,below],'show':[face(t),below]})); os.replace(n,o); good.append(m); tick()
        stdout.write('USAGE 1.0 1\n'); stdout.close()
    def wait(s): return s.rc
    def kill(s): pass
def clean(rows):   # what a build from nothing would make
    show={}; made={}
    for f,(t,imp) in enumerate(rows): b=[show[i] for i in imp]; made[f]=[t,b]; show[f]=[face(t),b]
    return made
def build(W,rows,old,only,store):   # STILL=0: the thread of that net never ends and would keep every one of these builders in memory
    (W/'s').mkdir(exist_ok=True)
    for f,(t,imp) in enumerate(rows): (W/'s'/f'F{f}.lean').write_text(text(t,imp))
    order=list(range(len(rows))); rnd.shuffle(order); (W/'list').write_text(''.join(f'F{f}.lean\n' for f in order)); a=W/'o'/'times.tsv'; at=a.stat().st_size if a.exists() else 0
    for k in('OLD','STOP','STORE'): os.environ.pop(k,None)
    os.environ.update(SHARED='0',STORE=str(store or ''),LOW_GB='0.001',PULSE='1e9',STILL='0'); NOTES and os.environ.update(ILEAN='1',ASKED=str(rnd.randint(0,1))); old and os.environ.update(OLD='try' if only else '1',STOP='1'); count.clear(); good.clear()
    sys.argv=['build.py',str(W/'s'),str(W/'o'),str(W/'list'),'1']; g={'__name__':'__main__','__file__':B}; P=subprocess.Popen; subprocess.Popen=Lean; os.link=link; out=io.StringIO(); dead=False
    try:
        with contextlib.redirect_stdout(out),contextlib.redirect_stderr(out): STEPS and inside.__setitem__(0,1); exec(C,g)
    except Kill: dead=True
    except SystemExit as e:   # its code is its word to every caller: 0 = every file `ok`, 1 = not every one; anything else: it broke off, so this test tests nothing
        c=g['END'][0]; want=int(any(g['state'].get(f'F{f}')!='ok' for f in order))
        if e.code!=c or c not in(0,1): raise RuntimeError(f'the builder broke off: {e.code}, {c}')
        codes[c]+=1; c==want or wrong.append(('exit code',c,want))
    else: raise RuntimeError('the builder ended without an exit code')
    finally:
        if hasattr(g.get('LOCK'),'close'): g['LOCK'].close()   # a real builder ends here and its lock with it; this process lives on
        subprocess.Popen=P; os.link=real; STEPS and inside.__setitem__(0,0)
    return g.get('state',{}),dead,out.getvalue(),g.get('needless',0)
def keyed(rows,f): return [rows[f][1],[keyed(rows,i) for i in rows[f][1]]]   # the names of the imports, all the way down
NOTES=os.environ.get('NOTES')   # NOTES=1: some passes write notes (ASKED=1), some do not; wherever a file has notes they must be of the compile that lies there
count=[]; good=[]; codes=[0,0]; lines=[]; mine=[]; wrong=[]; T=dict(passes=0,compiles=0,needless=0,alarms=0,killed=0,taken=0,searches=0)
STEPS=int(os.environ.get('STEPS') or 0)   # STEPS=N: a kill can come at any of the first N steps in the file system, not only at a compile or a link
if STEPS:
    def before(o,n):
        f=getattr(o,n)
        def g(*a,**k): inside[0] and tick(); return f(*a,**k)
        setattr(o,n,g)
    inside=[0]; [before(pathlib.Path,n) for n in('write_bytes','write_text','rename','unlink','mkdir')]; before(shutil,'copyfile')
base=pathlib.Path(tempfile.mkdtemp(dir=HERE))
for h in range(N):
    W=base/str(h); W.mkdir(); n=rnd.randint(2,7); hard=h%2; store=None
    if hard: store=W/'store'; store.mkdir()
    rows=[(rnd.randint(1,9)*10+rnd.randint(0,2),sorted(rnd.sample(range(f),min(f,rnd.choice([0,1,1,2]))))) for f in range(n)]; seen=[rows]; note={}; K=rnd.randint(2,6); num=[n,K]; res=[]
    for k in range(K):
        if k:
            r=rnd.random()
            if r<.2: rows=rnd.choice(seen)   # a put-back
            elif r<.65:
              rows=list(rows)
              for f in rnd.sample(range(n),min(n,rnd.choice([1,1,2,3]))): t,i=rows[f]; rows[f]=(t//10*10+rnd.randint(0,2),i) if rnd.random()<.35 else (rnd.randint(1,9)*10,i) if rnd.random()<.7 else (t,sorted(rnd.sample(range(f),min(f,rnd.randint(0,2)))))
            seen.append(rows)
        only=had and rnd.random()<.2; old=only or rnd.random()<.6; kill[0]=rnd.randint(1,STEPS or 12) if hard and rnd.random()<.3 else 0
        num+=[int(old),int(only)]+[x for t,i in rows for x in(t,len(i),*i)]
        st,dead,out,alarm=build(W,rows,old,only,store); T['passes']+=1; T['compiles']+=len(count); T['alarms']+=alarm; T['killed']+=dead; T['searches']+=only
        want=clean(rows); key={f:json.dumps([want[f],keyed(rows,f)]) for f in want}
        for m,s in st.items():
            f=int(m[1:])
            if s=='ok' and json.loads((W/'o/lib'/(m+'.olean')).read_text())['made']!=want[f]: wrong.append((h,k,m,'ok, but not from its present text and imports'))
            a=W/'o/ilean'/(m+'.asked')
            if NOTES and s in('ok','old') and a.exists():
                T['notes']=T.get('notes',0)+1
                if json.loads(a.read_text())!=json.loads((W/'o/lib'/(m+'.olean')).read_text())['made']: wrong.append((h,k,m,'notes of another compile'))
        for m in good:   # a second success for the same key with no other key in between: needless. Not for a search, and not for what a kill broke off
            f=int(m[1:])
            if note.get(f)==key[f]: T['needless']+=1; wrong.append((h,k,m,'compiled again for the same key'))
            note[f]=key[f] if not dead and (st.get(m)=='ok' or not only) else None
        for m,s in st.items():
            if m in count and m not in good: note[int(m[1:])]=None
            if s=='ok' and m not in good: note[int(m[1:])]=key[int(m[1:])]   # kept, or from the store: the disk has this key now
        if not dead and set(count)&set(good)!=set(good): wrong.append((h,k,'','count'))
        T['taken']+=sum(s=='ok' for s in st.values()) if store else 0
        if not dead and len(st)!=n: wrong.append((h,k,out[-300:],'not every file has an outcome'))
        res.append(' '.join(st.get(f'F{f}','-') for f in range(n))+' | '+' '.join(map(str,sorted(int(m[1:]) for m in count))))
    if not hard: lines.append(' '.join(map(str,num))); mine.append('\t'.join(res))
    shutil.rmtree(W)
base.rmdir(); T.pop('taken')
lean=subprocess.run([HERE/'run','runs'],input='\n'.join(lines)+'\n',text=True,capture_output=True).stdout.splitlines(); assert len(lean)==len(mine)
d=[i for i,(a,b) in enumerate(zip(lean,mine)) if a.rstrip()!=b.rstrip()]
if had:   # the rule itself, on every input
    f=next(x for x in ast.parse(code).body if isinstance(x,ast.FunctionDef) and x.name=='next_'); g={}; exec(compile(ast.Module([f],[]),B,'exec'),g); S=['ok','old','error','needs','owed']; bad=rowsn=0
    for l in subprocess.run([HERE/'run','table'],text=True,capture_output=True).stdout.splitlines():
        c,b,n,a=l.split(); b,n=int(b),int(n)
        if c=='1': x=[bool(n>>i&1) for i in range(9)]; rowsn+=1; bad+=g['next_'](*x[:5],[s for i,s in enumerate(S) if b>>i&1],*[(lambda v=v:v) for v in x[5:]])!=a
    print(f'rule: {rowsn} inputs, {bad} differ'); wrong+=[('rule',)]*bool(bad)
wrong+=[('alarms and needless compiles differ',)]*(had and T['alarms']!=T['needless'])
print(f'{N} histories',T,f'exit codes 0 and 1: {codes}',f'; {len(lines)} compared with Lean, {len(d)} differ; {len(wrong)} wrong'); 
for i in d[:1]: print(lines[i],'\nlean ',lean[i],'\nbuild',mine[i])
import collections; print(dict(collections.Counter(w[-1] for w in wrong)),wrong[:2]); sys.exit(bool(d or wrong))

"""killed.py BUILD.PY: the real build.py (fake `lean` as in runs.py) is ended with SIGKILL at EVERY step it does in the file system, one after the other, while it takes a file from the
store (A) or compiles a new text (B); then the first text is put back and built again. Wrong: an outcome `ok` whose .olean was not made from the present text. In the second build nothing dies."""
import sys,os,signal,shutil,pathlib,tempfile
src=open(pathlib.Path(__file__).with_name('runs.py')).read().split("NOTES=os")[0]+"NOTES=None"; sys.argv=[sys.argv[0],sys.argv[1],'0']; exec(compile(src,'runs.py','exec'))
STEPS=0; count=[]; good=[]; codes=[0,0]; wrong=[]; steps=[0]; at=[0]; pid=os.getpid()
def step():
    if os.getpid()!=pid: steps[0]+=1; steps[0]==at[0] and os.kill(os.getpid(),signal.SIGKILL)
def before(o,n):
    f=getattr(o,n)
    def g(*a,**k): step(); return f(*a,**k)
    setattr(o,n,g)
for n in('write_bytes','write_text','rename','unlink','mkdir','chmod'): before(pathlib.Path,n)
before(shutil,'copyfile'); before(os,'replace')
def link(a,b,**k): step(); real(a,b,**k)
base=pathlib.Path(tempfile.mkdtemp(dir=HERE)); one,two,new=[(11,[]),(31,[0])],[(21,[]),(31,[0])],[(51,[]),(31,[0])]; bad=[]; total=0
for name,mid in(('A: from the store',two),('B: compiled',new)):
    k=0
    while True:
        k+=1; W=base/f'{name[0]}{k}'; W.mkdir(); (W/'store').mkdir()
        for rows in(one,two,one): build(W,rows,True,False,W/'store')
        at[0]=k; steps[0]=0; p=os.fork()
        if p==0:
            r=1
            try: r=0 if len(build(W,mid,True,False,W/'store')[0])==2 else 1
            finally: os._exit(r)
        r=os.waitpid(p,0)[1]; dead=os.WIFSIGNALED(r) and os.WTERMSIG(r)==signal.SIGKILL; at[0]=0
        if r and not dead: sys.exit(f'{name}, step {k}: the builder ended by itself with {r}, so this test tests nothing')
        for rows in(one,mid):   # the text put back, then the new one again
            want=clean(rows); st,_,out,_=build(W,rows,True,False,W/'store')
            for f in want:
                try: made=json.loads((W/'o/lib'/f'F{f}.olean').read_text())['made']
                except OSError: made=None
                if st.get(f'F{f}')!='ok' or made!=want[f]: bad.append((name,k,f'F{f}',st.get(f'F{f}'),'made from',made,'should be',want[f]))
        shutil.rmtree(W)
        if not dead: break
    total+=k-1; print(f'{name}: killed at each of {k-1} steps')
base.rmdir(); print(f'{total} kills, {len(bad)} wrong',*bad[:2],sep='\n'); print(f'exit codes: {len(wrong)} wrong'); sys.exit(bool(bad or wrong))

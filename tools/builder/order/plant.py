"""plant.py BUILD.PY: makes bugs/*.py anew from this builder, each with one planted fault; a place that is not there exactly once is an error. bugs/killed-*.py are for killed.py."""
import sys,pathlib,shutil
B=pathlib.Path(sys.argv[1]).resolve(); s=B.read_text(); D=pathlib.Path(__file__).resolve().parent/'bugs'; shutil.rmtree(D,ignore_errors=True); D.mkdir(); [shutil.copy(B.with_name(x),D) for x in('owed.py','asked.so')]
def plant(name,*ab):
    t=s
    for a,b in ab: assert t.count(a)==1,(name,t.count(a),a); t=t.replace(a,b)
    (D/(name+'.py')).write_text(t)
WAS=("if old and (bad or only) and same()","if old and same()")
plant('was',WAS)
plant('blind',WAS,("get(own)==mine[m]:   # the same text on","False:   # the same text on"))
plant('face',("below=b''.join(fo[x] for x in ds); okey","below=b''; okey"))
plant('nostop',("(not old or stop and red): return 'wait'","not old: return 'wait'"))
plant('killed-fetch',("        for e in('.key','.own','.full','.below','.by','.sum'): L(m,e).unlink(missing_ok=True)   # first: broken off below, the old note would speak for the new file\n",""))
two=[l+'\n' for l in s.split('\n') if l.startswith("    if s=='ok' or s=='old' and OWED: sign(m,") or l.startswith("    if s!='error': L(m,'.own').write_bytes(mine[m]); DID.write")]
plant('killed-order',(two[0]+two[1],two[1]+two[0]))   # as it was until 31 Dec: the note "compiled" before the key
plant('notes',("        for e in(*NOTES,'asked-red','beats-red'): (OUT/'ilean'/(m+'.'+e)).unlink(missing_ok=True)   # the store may have none: then those of the old compile would lie beside the new file\n",""))

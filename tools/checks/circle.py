# circle.py ROOT: do the files of a Lean tree import each other in a circle? Exit 1 and one circle if so; missing own imports are counted.
import sys,os
R=sys.argv[1]; D={}
for r,ds,fs in os.walk(R):
    ds[:]=[d for d in ds if d not in ('.git','.lake') and not all(os.path.exists(os.path.join(r,d,t,'build.sh')) for t in ('auto','export'))]   # a copy of our tools (gln/tools) is no text of the project
    for f in fs:
        if f.endswith('.lean'):
            p=os.path.join(r,f); m=os.path.relpath(p,R)[:-5].replace('/','.'); s=[]; c=0
            with open(p,encoding='utf-8') as h:
                for l in h:
                    t=l.strip()
                    if c or t.startswith('/-'): c+=t.count('/-')-t.count('-/'); continue
                    if not t or t.startswith('--') or t=='module' or t=='prelude': continue
                    w=t.split()
                    while w and w[0] in('public','private','meta'): w=w[1:]
                    if not w or w[0]!='import': break
                    s.append([x for x in w[1:] if x!='all'][0])
            D[m]=s
tops={m.split('.')[0] for m in D}; miss=sum(1 for s in D.values() for x in s if x not in D and x.split('.')[0] in tops)
st={}
for a in D:
    if a in st: continue
    st[a]=1; path=[(a,iter(D[a]))]
    while path:
        n,it=path[-1]
        for x in it:
            if x not in D: continue
            if st.get(x)==1: i=[p for p,_ in path].index(x); print('circle:',' -> '.join([p for p,_ in path[i:]]+[x])[:1500]); sys.exit(1)
            if x not in st: st[x]=1; path.append((x,iter(D[x]))); break
        else: st[n]=2; path.pop()
print(f'{len(D)} files, {sum(map(len,D.values()))} imports, no circle; {miss} own imports without a file')

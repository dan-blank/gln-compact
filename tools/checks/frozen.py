"""frozen.py OLD NEW TABLE LIST FACTS PROJECT ROWS: is what the main theorems reach untouched? TABLE: declarations.tsv of OLD. Exit 0 no, 1 rows told, 2 could not look.
1. no name of LIST is a constant of the published export (FACTS: all that the main theorems reach);  2. none is declared in PROJECT/Challenge.lean;
3. every declaration that is not on LIST stands in NEW with its whole text, in the same file and order;  4. what else went or came: counted by the first word of the line;
5. the files that no plan may change (FROZEN) are those of PROJECT, where NEW has them.
ROWS: what was found, FILE and NAME in columns 2 and 3."""
import sys,re,os,collections,difflib
OLD,NEW,TABLE,LIST,FACTS,PROJECT,ROWS=sys.argv[1:8]; rows=[]
def blind(t): print(t); sys.exit(2)
def text(*p): return open(os.path.join(*p),encoding='utf-8').read()
only=collections.defaultdict(set); names=collections.defaultdict(list)
for l in open(LIST):
    f,m=l.rstrip('\n').split('\t'); only[f].add(m)
    if not m.startswith('line '):
        for n in m.split(): names[n].append(f)
n=0
with open(FACTS) as h:
    head=next(h,'').rstrip('\n').split('\t')
    if 'name' not in head: blind(f'FACTS has no column `name`: {head[:5]}')
    k=head.index('name')   # by its title: the wrong column finds nothing and looks right
    for l in h:
        w=l.split('\t',k+1)[k].rstrip('\n'); n+=1
        if w in names: rows.append(('export',names[w][0],w,'the main theorems reach it'))
if not n: blind('FACTS has no row')
print(f'1. {n} constants in the export, {len(names)} names on the list, {len(rows)} of them among the constants')
TOP=re.compile(r'^(?=[@a-z#/\[])',re.M); MOD=r'(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|nonrec|noncomputable|unsafe|partial|scoped|local)\s+)*'
DECL=re.compile(MOD+r'(?:def|abbrev|theorem|lemma|structure|class inductive|class|inductive|instance|opaque|irreducible_def)\b\s*(?:\(priority[^)]*\)\s*)?([^\s:({\[⦃]*)')
def decls(t):
    ns=[]; out=set()
    for x in TOP.split(t):
        w=x.split(None,2)
        if not w: continue
        if w[0]=='namespace': ns.append(w[1])
        elif w[0]=='section' or w[0] in('noncomputable','public') and w[1:2]==['section']: ns.append(None)
        elif w[0]=='end': ns and ns.pop()
        else:
            m=DECL.match(x)
            if m and m[1]: out.add('.'.join([*(y for y in ns if y),m[1]]).split('_root_.')[-1])
    return out
ch=decls(text(PROJECT,'Challenge.lean')); hit=sorted(set(names)&ch); rows+=[('challenge',names[x][0],x,'Challenge.lean declares it') for x in hit]
if not ch: blind('no declaration read in Challenge.lean')
print(f'2. {len(ch)} declarations in Challenge.lean, {len(hit)} of them on the list')
decl=collections.defaultdict(list)
for l in open(TABLE):
    w=l.split('\t',7); decl[w[1]].append((int(w[2]),int(w[3]),w[5] or 'line '+w[2],w[6]))
kept=changed=gone=seen=0; went=collections.Counter(); came=collections.Counter(); less=[]; empty=[]; bare=0
for d,ds,fs in os.walk(OLD):
    ds.sort()
    for f in sorted(fs):
        if not f.endswith('.lean'): continue
        f=os.path.relpath(os.path.join(d,f),OLD); seen+=1; old=text(OLD,f); new=text(NEW,f) if os.path.exists(os.path.join(NEW,f)) else None
        if new==old: continue
        ol=old.split('\n'); r=sorted(decl[f])
        if new is None:
            gone+=1; rows+=[('lost',f,m,'the file is gone, but this is not on the list') for _,_,m,_ in r if m not in only[f]]; continue
        changed+=1; at=0; cover=set(); bare+=not r
        if r and all(m in only[f] for _,_,m,_ in r): empty.append(f)
        for a,b,m,st in r:
            if m in only[f]: cover|=set(range(a-1,b)); continue
            t='\n'.join(ol[a-1:b]).rstrip(); j=new.find(t,at); kept+=1
            if j<0:   # an `open X in` before it may have gone with a namespace that is empty now: told apart, `opens` judges it; all other text must be there
                t2='\n'.join(l for l in t.split('\n') if not re.fullmatch(r'\s*open [^()]* in\s*',l)); j=new.find(t2,at) if t2!=t else -1
                if j>=0: less.append((f,m)); t=t2
            if j<0: rows.append(('lost',f,m,'another text or place'))
            else: at=j+len(t)
        nl=new.split('\n')
        for d_ in difflib.SequenceMatcher(None,ol,nl,autojunk=False).get_opcodes() if len(ol)<4000 else []:
            if d_[0]!='equal':
                for i in range(d_[1],d_[2]):
                    if i not in cover and ol[i].strip(): went[ol[i].split()[0]]+=1
                for x in nl[d_[3]:d_[4]]:
                    if x.strip(): came[x.split()[0]]+=1
if not seen or not changed+gone: blind(f'{seen} files compared, none of them changed')
print(f'3. {seen} files compared: {gone} gone, {changed} changed ({bare} of these without a row in TABLE); in them {kept} declarations stay')
print('   nothing is left in, but the file stands:',len(empty),empty[:5]); print('   only without an `open .. in` before it (`opens` judges):',len(less),less[:3])
print('4. lines that went and are of no declaration of the list, by first word:',went.most_common(12)); print('   lines that are new:',sum(came.values()),came.most_common(8))
same=not_there=0
for f in os.environ.get('FROZEN','Challenge.lean comparator.json lakefile.toml lake-manifest.json lean-toolchain').split():
    if not os.path.exists(os.path.join(PROJECT,f)): blind(f'PROJECT has no {f}')
    if not os.path.exists(os.path.join(NEW,f)): not_there+=1; os.path.exists(os.path.join(OLD,f)) and rows.append(('file',f,f,'the frozen file is gone'))
    elif text(NEW,f)!=text(PROJECT,f): rows.append(('file',f,f,'the frozen file is another one'))
    else: same+=1
print(f'5. frozen files: {same} the same, {not_there} not part of NEW')
open(ROWS,'w').writelines('\t'.join(r)+'\n' for r in rows); print(len(rows),'rows told'); sys.exit(bool(rows))

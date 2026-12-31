"""Which files need no compile now though something below them changed: they name nothing that changed ("owed"). Only read when OWED is set.
owed(before, now, imports_before, imports_now, ours) -> {file: why}; the texts by module name, why = '' for owed. A file is not owed when
 it was edited or is new; a file it imports (directly or not) changed something that acts without being named (`wide`); a word of its text, or a part
 of a dotted word, is the last part of a name that changed (so `x.foo` counts as well); its imports became fewer or more; a file that must compile needs it."""
import re,collections
KIND=re.compile(r'(?:(?:private|protected|public|noncomputable|nonrec|partial|unsafe)\s+)*(theorem|lemma|def|abbrev|structure|inductive|opaque|axiom|alias|irreducible_def)\b\s*([^\s:({\[⦃]+)?')
ATTR=re.compile(r'@\[([^\]]*)\]\s*'); MILD=re.compile(r'(deprecated|inline|reducible|irreducible|nolint|always_inline|noinline|specialize)\b')
IDENT=re.compile(r"[^\s.()\[\]{}⟨⟩⦃⦄,:;|«»@#`\"$%&*+\-/<>=\\^~∘•·×∀∃∑∏∫λ¬∧∨↔→←↦∈∉⊆⊂∪∩≤≥≠≃≅≈∣]+"); TOP=re.compile(r'^(?=[@a-z#\[])',re.M)
OPEN=re.compile(r'\b(?:open|export)\b([^\n]*(?:\n[ \t]+[^\n]*)*)'); PART=re.compile(r'(?:(?:noncomputable|public|meta)\s+)*section\b|(?:namespace|end|variable|variables|include|omit|universe|set_option)\b'); NONE=re.compile(r'(?:example\b|#|import\b|public import\b|module\b)')
def bare(t):   # without comments
    out=[]; d=0; i=0
    for m in re.finditer(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"',t):
        s=m[0]
        if d==0: out.append(t[i:m.start()])
        if s=='/-': d+=1
        elif s=='-/': d=max(0,d-1)
        elif s.startswith('--'):
            if d and s.rstrip().endswith('-/'): d-=1
        elif d==0: out.append(s)
        i=m.end()
    return ''.join(out)+(t[i:] if d==0 else '')
def blocks(t,face):   # [(namespace, text without the proof of a theorem)]
    parts=[]
    for b in TOP.split(bare(t)):
        if parts and re.search(r'(?:\bin|\]|noncomputable)\s*\Z',parts[-1]) and re.match(r'@\[|(?:omit|open|set_option|include|noncomputable|private|attribute)\b',parts[-1]) and not parts[-1].startswith('attribute') : parts[-1]+=b
        elif b.strip(): parts.append(b)
    ns=[]; out=[]
    for b in parts:
        if (m:=re.match(r'(namespace|(?:(?:noncomputable|public|meta)\s+)*section|end)\b[ \t]*(\S*)',b)):
            if m[1]=='end': ns and ns.pop()
            else: ns.append(m[2] if m[1]=='namespace' else '')
        head=re.match(r'(?:(?:omit|open|set_option|include)\b(?:(?!\bin\b).)*\bin\s+)*',b,re.S).end()   # `open X in theorem ..` is a theorem
        out.append(('.'.join(x for x in ns if x),' '.join((b[:head]+face(b[head:])).split()),head))
    return out
def spaces(D):   # every namespace that exists after these blocks
    for ns,b,*_ in D:
        n=(m[2] or '') if (m:=KIND.search(b)) else ''; p=[x for x in (ns+'.'+n).split('.') if x]
        for i in range(1,len(p)+(not n)): yield '.'.join(p[:i])
def change(old,new,face,strict=True):   # -> (why it acts unnamed or '', last parts of the names that changed, namespaces that are gone from it)
    A,B=[collections.Counter(x[:2] for x in blocks(t,face)) for t in(old,new)]; wide=''; names=set(); part=False; full=[set(),set()]
    for side,D in enumerate((A-B,B-A)):
        for ns,b in D:
            b=re.sub(r'\A(?:(?:omit|open|set_option|include)\b(?:(?!\bin\b).)*? in )+','',b)
            for a in iter(lambda: ATTR.match(b),None):
                if not all(MILD.match(x.strip()) for x in a[1].split(',')): wide=wide or 'attribute'
                b=b[a.end():]
            if NONE.match(b): continue
            if PART.match(b) or (not strict or not new) and re.match(r'open\b|local\b|attribute \[(?:local|-)',b): part=bool(new); continue   # in a file that is gone these reach nobody
            if not (m:=KIND.match(b)): wide=wide or re.match(r'\S+',b)[0]; continue
            if 'deriving' in b: wide=wide or 'deriving'
            k,n=m[1],(m[2] or '').replace('«','').replace('»','')
            if not n or n[0]=='⟨': wide=wide or k; continue
            names.add(n.split('.')[-1]); full[side].add((k,ns+'.'+n))
            # Fields of a structure that is gone need no look: who uses `x.field` names the structure, or something else that changed with it.
    if any(k not in('theorem','lemma') for k,_ in full[0]&full[1]): wide=wide or 'definition says something else'
    if part: names|={(m[2] or '').split('.')[-1] for _,b in A|B if (m:=KIND.search(b))}   # variables or sections changed: any statement of the file may say something else
    return wide,names-{''},{*spaces(A)}-{*spaces(B)}
def owed(before,now,ib,ia,ours,face,strict=True):
    M=sorted(set(before)|set(now)); bit={m:1<<i for i,m in enumerate(M)}; ext=[{},{}]; clo=[{},{}]
    for s,imp in enumerate((ib,ia)):   # what a file sees of ours (bits) and of the libraries
        def up(m,imp=imp,C=clo[s],E=ext[s]):
            todo=[m]
            while todo:
                x=todo[-1]; mine=[y for y in imp.get(x,()) if ours(y)]; wait=[y for y in mine if y not in C and y!=x]
                if wait: todo+=wait; continue
                todo.pop(); c=bit.get(x,0); e={y for y in imp.get(x,()) if not ours(y)}
                for y in mine: c|=C[y]; e|=E[y]
                C[x]=c; E[x]=frozenset(e)
        for m in imp: m in clo[s] or up(m)
    changed={m:change(before.get(m,''),now.get(m,''),face,strict) for m in M if before.get(m)!=now.get(m)}
    wide=0; named=collections.defaultdict(int); touched=0; lost={x for c in changed.values() for x in c[2]}; has=collections.defaultdict(int)
    for m in now if lost else ():
        for x in {*spaces(blocks(now[m],face))}&lost: has[x]|=bit[m]
    for m,(w,ns,_) in changed.items():
        touched|=bit[m]; wide|=bit[m] if w else 0
        for n in ns: named[n]|=bit[m]
    why={}; name={v:k for k,v in bit.items()}
    for m in now:
        if m in changed: why[m]='edited'; continue
        a,b=clo[0][m],clo[1][m]; see=a|b
        if not (see&touched): continue
        if (w:=wide&see): why[m]='unnamed: '+changed[name[w&-w]][0]; continue
        if ext[0][m]!=ext[1][m] or any(name_ in now and name_ in before for name_ in bits(a^b,name)): why[m]='imports'; continue
        opened={x for o in OPEN.findall(now[m]) for x in IDENT.findall(o)} if lost else ()   # `open` of a namespace that no file it sees has any more fails
        why[m]='named' if any(named[x]&see for x in set(IDENT.findall(now[m])) if x in named) or any(x.split('.')[-1] in opened and not has[x]&b for x in lost) else ''
    todo=[m for m in why if why[m]]
    while todo:
        for y in ia[todo.pop()]:
            if why.get(y)=='': why[y]='needed'; todo.append(y)
    return why,changed
def bits(x,name):
    while x: b=x&-x; yield name[b]; x^=b

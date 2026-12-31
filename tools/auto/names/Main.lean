import Resolve
open Lean

structure Stat where
  refs : Nat := 0
  plain : Nat := 0
  dots : Nat := 0
  other : Nat := 0       -- the text does not say this name (notation, `⟨⟩`, ...): not looked at
  wrong : Nat := 0       -- plain name, but this program found something else in the old text
  many : Nat := 0
  sample : Array String := #[]

/-- (name, module of its edit) -> (what stays, the module of that); no module: any -/
abbrev Goes := Std.HashMap (Name × Name) (Name × Name)

/-- Where a name goes with the plan, as file `me` means it, also what Lean made of it (`foo.bar` with `foo`). An edit counts for the declaration of its own
module: another file can have a private one of the same name that stays, or goes elsewhere. -/
partial def image (a : Ctx) (mp : Goes) (n : Name) (from_ : Name := .anonymous) (k := 0) : Name :=
  if k > 20 then n else
  let mods := fun (x : Name) =>
    if !from_.isAnonymous then [from_] else
    let es := ((a.w.ents.getD x #[]).filter (·.old)).toList
    if es.any (·.m == a.me) then [a.w.mods[a.me]!.name] else
    let see := es.filter fun e => a.lvl.get! e.m != 0 && !e.prvO
    (if see.isEmpty then es else see).map fun e => a.w.mods[e.m]!.name
  let rec up (x : Name) (rest : List String) : Name :=
    match mp[(x, Name.anonymous)]? <|> (mods x).findSome? (fun m => mp[(x, m)]?) with
    | some (b, m) => image a mp (rest.foldl .str b) m (k+1)
    | none => match x with | .str p s => up p (s :: rest) | _ => n
  up n []

def sfx (a b : Name) : Bool := let a := a.replacePrefix `_root_ .anonymous; a == b || (toString b).endsWith ("." ++ toString a)

/-- `body`: these need the inside of a definition -/
def opensBody (x : Txt) (k : Nat) : Bool := Id.run do
  let tac := fun s => ["simp","simp_rw","dsimp","rw","simpa","simp_all","unfold","delta","erw","rwa","simp_arith"].contains s
  let mut i := k; let mut d := 0
  for _ in [0:60] do
    if i == 0 then break
    i := i - 1; let t := x.toks[i]!.t
    if t == "unfold" || t == "delta" then return d == 0
    if t == "]" then d := d + 1
    if t == "[" then
      if d > 0 then d := d - 1 else
        for j in [i - min i 5:i] do if tac x.toks[j]!.t then return true
        return false
  return false

/-- merges and citations join names into groups with one meaning -/
partial def rep (g : Std.HashMap Name Name) (n : Name) : Name := match g[n]? with | some m => if m == n then n else rep g m | none => n

/-- `write X` for a word with projections behind the name: they stay -/
def withRest (cure : String) (rest : List Name) : String :=
  if rest.isEmpty then cure else match cure.splitOn "write " with
    | [a, b] => match b.splitOn " " with | x :: more => " ".intercalate ((a ++ "write " ++ rest.foldl (fun s n => s ++ "." ++ n.toString) x) :: more) | _ => cure
    | _ => cure

/-- words after which a term starts anew: a call needs no brackets there -/
def starters : List String := ["exact","apply","refine","by","have","from","show","then","else","in","at","with","return","using","simpa","calc","do","if","suffices","exacts","rcases","cases","obtain","nlinarith","fun","rw","simp","exact_mod_cast","apply_fun","match","induction","convert","absurd_by","haveI","letI"]

/-- `h.x a` where the lemma is no longer under the type of `h`: `B.x h a`, with `h` where its type stands among the explicit arguments (by name, if that is
not the first). Gives the place, the text that goes and the cure. `name`: the cure of the name alone (`write B.x`, perhaps with an import). -/
def undot (w : W) (x : Txt) (p : Nat) (last : String) (T c want : Name) (name : String) : Nat × String × String := Id.run do
  let ti := tokAt x p; let t := x.toks[ti]!; let no := fun (s : String) => (p, t.t, "none: a call with a dot, " ++ s)
  let some full := (name.splitOn "write ")[1]? | return (p, t.t, if name.startsWith "none" then name else "none: a call with a dot, " ++ name)
  let full := (full.splitOn " ").head!; let front := (name.splitOn "write ").head!
  let cs := t.t.splitOn "."
  let i := cs.findIdx (· == last)
  if i ≥ cs.length then return no "not read"
  let pre := ".".intercalate (cs.take i); let post := cs.drop (i+1)
  let mut a := t.s; let mut recv := pre
  if t.dot then
    -- `.x`: only the name; `(..).x`: the bracket goes along
    let ch := if t.s < 2 then ' ' else x.cs[t.s-2]!
    if ch == ')' || ch == '⟩' then
      let mut d := 0; let mut j := ti
      for _ in [0:ti] do
        j := j - 1; let u := x.toks[j]!.t
        if [")","⟩","]","}"].contains u then d := d + 1
        if ["(","⟨","[","{"].contains u then d := d - 1
        if d == 0 then break
      a := x.toks[j]!.s
      if a > 0 && !(x.cs[a-1]!.isWhitespace || "([{⟨,←¬-".contains x.cs[a-1]!) then return no "not read"
      recv := x.str a (t.s-1) ++ (if pre == "" then "" else "." ++ pre)
    else if pre == "" && (ch.isWhitespace || "([{⟨,←".contains ch) then
      return (t.s, t.t, "none: a call with a dot, the type is the expected one")
    else return no "not read"
  if recv == "" then return no "not read"
  if lineOf x a != lineOf x p then return no "over two lines"
  -- which explicit argument is it
  let args := fun (e : Expr) => Id.run do
    let mut e := e; let mut r := #[]
    while e.isForall do
      if e.bindingInfo! == .default then r := r.push (e.bindingName!, e.bindingDomain!.getForallBody.getAppFn.constName?)
      e := e.bindingBody!
    return r
  let some old := w.tys[c]? | return no "its arguments are not known"
  let new := args (w.tys.getD want old); let old := args old
  let some k := old.findIdx? (·.2 == some T) | return no "no argument has this type"
  if new.size != old.size then return no "the arguments differ"
  let arg := if k == 0 then recv else s!"({new[k]!.1.eraseMacroScopes} := {recv})"
  let bt := if (x.toks.getD (tokAt x a - 1) default).s < a then x.toks.getD (tokAt x a - 1) default else default
  let call := s!"{full} {arg}"
  if bt.t == "@" then return no "with @"
  let inner := !post.isEmpty || bt.dot || (bt.id && !starters.contains bt.t) || [")","⟩","]","}"].contains bt.t || bt.t.all Char.isDigit && bt.t != ""
  let text := x.str a (t.e)
  return (a, text, front ++ "write " ++ (if inner then "(" ++ call ++ ")" else call) ++ String.join (post.map ("." ++ ·)))

/-- Every new import line with what its two ends saw before: importer, imported, seen from the importer, seen from the imported (old text). -/
structure Edge where
  f : Nat
  i : Nat
  above : ByteArray
  below : ByteArray
def newEdges (w : W) (n : Nat) : Array Edge := Id.run do
  let mut r := #[]
  for f in [0:n] do
    let m := w.mods[f]!
    let new := m.inn.filter fun i => !m.io.any (·.m == i.m)
    if new.isEmpty then continue
    let above := lvlOf w f false
    for i in new do if above.get! i.m == 0 then r := r.push { f, i := i.m, above, below := lvlOf w i.m false }
  return r
/-- the new imports that bring module `g` to the reader, who did not see it -/
def bring (w : W) (es : Array Edge) (a b : Ctx) (g : Nat) : List String :=
  if g == a.me || a.lvl.get! g != 0 then [] else
    (es.filter fun e => (e.f == b.me || b.lvl.get! e.f != 0) && (e.i == g || e.below.get! g != 0) && e.above.get! g == 0).toList.map fun e => s!"{w.mods[e.f]!.name}>{w.mods[e.i]!.name}"

/-- A changed pair of words is one name in two spellings only if they end alike or the new one ends as the merge says; else the comparison of the
texts has put two strangers side by side. -/
def spelled (old new : String) (want : Name) : Bool :=
  let l := fun (n : Name) => match n with | .str _ s => s | _ => ""
  let cs := (nm new).components.map (l ·)
  cs.contains (l want) || cs.contains (l (nm old))

def check (edges : Array Edge) (gr : Std.HashMap Name Name) (w : W) (mp : Goes) (kept : Std.HashMap String (Array Name)) (nb : Nat) (f : File) : IO (Array String × Stat) := do
  let me := f.mod; let m := w.mods[me]!
  let a : Ctx := { w, me, new := false, lvl := lvlOf w me false }; let b : Ctx := { w, me, new := true, lvl := lvlOf w me true }
  let goes := fun (n : Name) => image a mp n
  let mut out := #[]; let mut st : Stat := {}
  let same := fun (x y : Name) => x == y || rep gr x == rep gr y
  -- last two words: what the name was before (empty: a word written by the plan), and the new imports that bring what is in the way, `;` between modules
  let sayC := fun (c : Name) (kind : String) (p : Nat) (t : String) (want : Name) (got : List Name) (cure : String) =>
    let l := lineOf f.n p; "\t".intercalate [kind, m.name.toString, toString (l+1), toString (p - f.n.lines[l]! + 1), t, want.toString, ",".intercalate (got.map toString), cure,
      ",".intercalate ((got.flatMap fun g => ((w.ents.getD g #[]).filter (fun e => e.new && !e.prvN)).toList.map fun e => w.mods[e.m]!.name).eraseDups.map toString),
      if c.isAnonymous then "" else c.toString,
      ";".intercalate ((((got.filter (· != want)).flatMap fun g => ((w.ents.getD g #[]).filter (fun e => e.new && !e.prvN)).toList.map (·.m)).eraseDups.map fun g => ",".intercalate (bring w edges a b g)).filter (· != ""))]
  let say := sayC .anonymous
  let mut mo : Memo := {}; let mut mn : Memo := {}
  -- names that come twice
  if f.changed then
    for (n, es) in (← pure (w.ents.fold (fun (r : Array (Name × Array Ent)) n es => if es.size > 1 then r.push (n, es) else r) #[])) do
      let see := fun (c : Ctx) (e : Ent) => (if c.new then e.new && (!e.prvN || e.m == me) else e.old && (!e.prvO || e.m == me)) && (e.m == me || c.lvl.get! e.m != 0)
      if (es.filter (see b)).size > 1 && (es.filter (see a)).size ≤ 1 && !n.isInternalDetail && !reserved n.getString! && (es.filter (see b)).any (·.m < nb) then
        let ms := (es.filter (see b)).toList
        -- Lean takes one theorem from two files if both say the same; but not in the file that declares it, private or not
        if ms.all fun e => e.m != me && e.th != 0 && e.th == ms.head!.th then continue
        out := out.push ("\t".intercalate ["twice", m.name.toString, "1", "1", "", n.toString, ",".intercalate (ms.map fun e => w.mods[e.m]!.name.toString), "", if (es.filter (see a)).isEmpty then "" else "one was seen", "", ";".intercalate (((ms.filter fun e => !see a e).map fun e => ",".intercalate (bring w edges a b e.m)))])
  -- `foo.{u, v}` whose dot was lost when the name was replaced: Lean cannot read the declaration
  if f.changed then
    for t in f.o.toks do
      if t.t == "{" && t.s > 0 && f.o.cs[t.s-1]! == '.' then
        if let some p := f.to[t.s]? then
          if p > 0 && f.n.cs[p-1]! != '.' then
            let k := cmdAt f.cn p
            out := out.push (say "level list" p (f.n.toks.getD (tokAt f.n p - 1) default).t (if k.decl.isAnonymous then `level else k.decl) [] "write a dot before the bracket")
  -- `open` lines
  if f.changed || true then
    for k in f.cn do
      let chain := (if k.decl.isAnonymous then k.inner.toList.reverse else []) ++ k.opens
      for o in chain do
        if mn.contains o.pos then continue
        let (ods, s) := (do let r ← b.decls ((chain.dropWhile (·.pos != o.pos)).drop 1); let x := b.opened o r; modify (·.insert o.pos x.1); return x : StateM Memo _).run mn
        mn := s
        for (n, p) in ods.2 do
          -- was it wrong before too (then this program does not understand it)?
          do
            let old := Id.run do
              for k in f.co do
                let chain := (if k.decl.isAnonymous then k.inner.toList.reverse else []) ++ k.opens
                for o' in chain do
                if (f.to.getD o'.pos (if f.changed then 0 else o'.pos)) == o.pos then
                  let r := ((a.decls ((chain.dropWhile (·.pos != o'.pos)).drop 1)).run {}).1
                  return (a.opened o' r).2.any (·.1 == n)
              return false
            if !old then out := out.push (say "open" p "" n [] "leave it out")
  let cure := fun (k : Cmd) (ods : List OpenDecl) (p : Nat) (pub : Bool) (want : Name) (old : Nat) => Id.run do
    let ok := fun (c : Ctx) => Id.run do
      let mut s : Name := .anonymous
      for z in want.components.reverse do
        s := z ++ s
        if c.resolve p pub k.ns ods s == [(want, 0)] && !selfCite k k.ns s then return some s
      let rt := `_root_ ++ want
      if c.resolve p pub k.ns ods rt == [(want, 0)] then return some rt
      return none
    let word := fun (s : Name) => let _ := old; s!"write {s}"
    match ok b with
    | some s => return word s
    | none =>
      for e in w.ents.getD want #[] do
        if e.new && !e.prvN && b.lvl.get! e.m % 4 < (if pub then 2 else 1) then
          if (lvlOf w e.m true).get! me != 0 || e.m == me then return "none: the import would make a circle"
          let l := b.lvl.set! e.m 2
          return s!"import {w.mods[e.m]!.name}" ++ (match ok { b with lvl := l } with | some s => " and " ++ word s | none => "")
      if (w.ents.getD want #[]).any fun e => e.new && e.prvN then return "none: private"
      return "none: gone"
  -- each name of the old text that Lean understood
  let js ← match Json.parse (← try IO.FS.readFile f.ilean catch _ => pure "") with | .ok j => pure j | .error _ => pure Json.null
  let mut done : Std.HashSet Nat := {}; let mut was : Std.HashMap String Name := {}
  let mut uses : Array (Name × Nat × Nat) := #[]
  if let .ok rs := js.getObjVal? "references" >>= (·.getObj?) then
    for (key, v) in rs.toArray do
      let .ok kj := Json.parse key | continue
      let .ok cs := (kj.getObjVal? "c").bind (·.getObjValAs? String "n") | continue
      let .ok us := v.getObjValAs? (Array (Array Json)) "usages" | continue
      for u in us do
        let g := fun i => (u.getD i .null).getNat?.toOption.getD 0
        uses := uses.push (privateToUserName cs.toName, lspPos f.o (g 0) (g 1), lspPos f.o (g 2) (g 3))
  else if f.changed then
    -- no index: every word that means something for this program
    out := out.push (say "no ilean" 0 "" .anonymous [] "")
    let mut bs := 1000000000; let mut bound : Std.HashSet String := {}
    for t in f.o.toks do
      if !t.id || t.dot then continue
      let k := cmdAt f.co t.s
      if k.decl.isAnonymous then continue
      -- a word that is bound in its own command
      if k.s != bs then
        bs := k.s; bound := {}
        for j in [tokAt f.o k.s:tokAt f.o k.e] do
          let u := f.o.toks[j]!
          if u.id && ((f.o.toks.getD (j+1) default).t == ":" && (f.o.toks.getD (j-1) default).t != "theorem" || ["fun","λ","∀","∃","intro","let","have","set","obtain","⟨","rintro","at"].contains (f.o.toks.getD (j-1) default).t) then bound := bound.insert u.t
      if bound.contains t.t then continue
      let (ods, mo') := (a.odsAt k t.s).run mo; mo := mo'
      if let (c, n) :: _ := a.resolve t.s (m.isMod && k.pub && t.s < k.sig) k.ns ods (nm t.t) then
        if n == 0 then uses := uses.push (c, t.s, t.e)
  for (c, s, e) in uses do
      let want := goes c
      st := { st with refs := st.refs + 1 }
      let ti := tokAt f.o (s+1) - 1; let t := f.o.toks.getD ti default
      if !(t.id && t.s ≤ s && e ≤ t.e) then st := { st with other := st.other + 1 }; continue
      let txt := f.o.str s e
      let k := cmdAt f.co s; let (ods, mo') := (a.odsAt k s).run mo; mo := mo'
      let pub := m.isMod && k.pub && s < k.sig
      let w0 := (f.o.toks.getD (tokAt f.o k.s) default).t; let bef := (f.o.toks.getD (ti-1) default).t
      -- names inside `open`, options, patterns: Lean reads them in another way
      if k.decl.isAnonymous && (w0 == "open" || w0 == "set_option") || bef == "|" || bef == "case" || bef == "set_option" then st := { st with other := st.other + 1 }; continue
      if s == t.s && !t.dot then
        let id := nm t.t; let r := a.resolve s pub k.ns ods id
        let part := id.getNumParts - (nm txt).getNumParts
        let selfO := selfCite k k.ns (nm txt)
        if !(r.contains (c, part)) then
          let open_ := match nm txt, c with | .str _ x, .str _ y => x == y | _, _ => false
          st := if open_ then { st with wrong := st.wrong + 1, sample := st.sample.push s!"{m.name}:{lineOf f.o s + 1}:{t.t} is {c}, found {r.map (·.1)}\t{(f.o.toks.getD (ti-1) default).t} _ {(f.o.toks.getD (ti+1) default).t}\tlvl {((w.ents.getD c #[]).filter (·.old)).toList.map fun e => (if e.m == me then 9 else a.lvl.get! e.m, e.prvO, decide (e.po ≤ s))}\tns {k.ns}\t{ods.map fun | .simple n _ => n | .explicit a _ => a}" } else { st with other := st.other + 1 }
          continue
        st := { st with plain := st.plain + 1, many := st.many + (if r.length > 1 then 1 else 0) }
        was := was.insert txt c
        let p' := if f.changed then f.to[t.s]? else some t.s
        let some p := p' | continue
        if done.contains p then continue
        let ni := tokAt f.n p; let t' := f.n.toks[ni]!; let id' := nm t'.t
        if f.pair.contains p && !spelled t.t t'.t want then continue
        done := done.insert p
        if (cmdAt f.cn p).decl.isAnonymous && ["open","p2m_open"].contains (f.n.toks.getD (tokAt f.n (cmdAt f.cn p).s) default).t then continue   -- looked at above
        let k' := cmdAt f.cn p; let (ods', mn') := (b.odsAt k' p).run mn; mn := mn'
        let pub' := m.isMod && k'.pub && p < k'.sig
        let r' := b.resolve p pub' k'.ns ods' id'
        let cu := withRest (cure k' ods' p pub' want t'.t.length) (id'.components.reverse.take part).reverse
        if selfCite k' k'.ns id' && !selfO then out := out.push (sayC c "itself" p t'.t want [k'.decl] cu)
        else if r'.isEmpty then out := out.push (sayC c "not found" p t'.t want [] (cu ++ s!" (in {k'.ns}, line {lineOf f.n k'.s + 1})"))
        else if !(r'.any fun x => x.1 == c || same x.1 want) then out := out.push (sayC c "other" p t'.t want (r'.map (·.1)) cu)
        else if r'.length > r.length then out := out.push (sayC c "ambiguous" p t'.t want (r'.map (·.1)) cu)
        else if m.isMod then
          let hid := fun (c : Ctx) (n : Name) (p : Nat) (pb : Bool) => (c.hits n p pb).any fun e => e.dfn && e.m != me && !e.exposed && c.lvl.get! e.m < 4
          if opensBody f.n ni && hid b want p pub' && !hid a c s pub then out := out.push (sayC c "body" p t'.t want [] "none: the definition is not open to other files")
      else if e == t.e || (s > t.s && f.o.cs.getD (s-1) ' ' == '.') then
        let .str T x := c | continue
        if txt != x then st := { st with other := st.other + 1 }; continue
        st := { st with dots := st.dots + 1 }
        let p' := if f.changed then f.to[t.s]? else some t.s
        let some p := p' | continue
        let t' := f.n.toks[tokAt f.n p]!
        if !(nm t'.t).components.contains (.mkSimple x) then continue
        let k' := cmdAt f.cn p; let pub' := m.isMod && k'.pub && p < k'.sig
        let (ods', mn') := (b.odsAt k' p).run mn; mn := mn'
        if want != goes T ++ .mkSimple x then
          if let (.str a y, .str q z) := (want, nm t'.t) then if a == goes T && z == x then
            out := out.push (sayC c "dot" p t'.t want [goes T] s!"write {q ++ Name.mkSimple y}"); continue
          let (q, txt', cu) := undot w f.n p x T c want (cure k' ods' p pub' want 0)
          out := out.push (sayC c "dot" q txt' want [goes T] cu)
        else if a.has c s (m.isMod && k.pub && s < k.sig) && !b.has want p pub' then
          let cu := cure k' [] p pub' want 0
          out := out.push (sayC c "dot not found" p t'.t want [] (if cu.startsWith "import " then (cu.splitOn " and ").head! else if cu.startsWith "none" then cu else "none: seen only inside proofs"))
      else st := { st with other := st.other + 1 }
  -- new words
  let oldIds : Std.HashSet String := f.freshOld.foldl (fun s p => s.insert (f.o.toks[tokAt f.o p]!).t) {}
  let before : Std.HashMap Name Cmd := if f.fresh.isEmpty && f.pair.isEmpty then {} else f.co.foldl (fun r k => if k.decl.isAnonymous then r else r.insert k.decl k) {}
  for i in f.fresh ++ (f.pair.toArray.map (tokAt f.n ·)) do
    let t := f.n.toks[i]!
    if !t.id || t.dot || done.contains t.s then continue
    let k := cmdAt f.cn t.s
    if k.decl.isAnonymous then continue
    if i > 0 && declWords.contains f.n.toks[i-1]!.t then continue
    let id := nm t.t
    let last := match id with | .str _ s => s | _ => ""
    let want? : List Name := match (if oldIds.contains t.t then was[t.t]? else none) with
      | some c => [goes c]
      | none => ((kept.getD last #[]).filter (sfx id)).toList
    if want?.isEmpty then continue
    let (ods, mn') := (b.odsAt k t.s).run mn; mn := mn'
    let pub := m.isMod && k.pub && t.s < k.sig
    let r := b.resolve t.s pub k.ns ods id
    let want := (want?.find? fun w => r.any (·.1 == w)).getD want?.head!
    let cu := cure k ods t.s pub want t.t.length
    if selfCite k k.ns id then out := out.push (say "itself" t.s t.t want [k.decl] cu)
    else if r.isEmpty && last.length < 3 then pure ()
    else if r.isEmpty then out := out.push (say "not found" t.s t.t want [] cu)
    else if !(r.any fun x => same x.1 want) then out := out.push (say "other" t.s t.t want (r.map (·.1)) cu)
    else if r.length > 1 && (match before[k.decl]? with
        | some o => oldIds.contains t.t && (a.resolve o.s pub o.ns ((a.odsAt o o.s).run {}).1 id).length ≥ r.length      -- it was so before
        | none => false) then pure ()
    else if r.length > 1 then out := out.push (say "ambiguous" t.s t.t want (r.map (·.1)) cu)
  return (out, st)

/-- the names in the statements of these declarations -/
def statements (f : File) (want : Std.HashSet Name) : IO (Array (Name × Nat × Array Name)) := do
  let .ok j := Json.parse (← try IO.FS.readFile f.ilean catch _ => pure "") | return #[]
  let .ok rs := j.getObjVal? "references" >>= (·.getObj?) | return #[]
  let mut r : Std.HashMap Nat (Array Name) := {}
  for (key, v) in rs.toArray do
    let .ok kj := Json.parse key | continue
    let .ok cs := (kj.getObjVal? "c").bind (·.getObjValAs? String "n") | continue
    let .ok us := v.getObjValAs? (Array (Array Json)) "usages" | continue
    for u in us do
      let g := fun i => (u.getD i .null).getNat?.toOption.getD 0
      let p := lspPos f.o (g 0) (g 1); let k := cmdAt f.co p
      if k.thm && p < k.sig && want.contains k.decl then r := r.alter k.s fun x => some ((x.getD #[]).push (privateToUserName cs.toName))
  return r.toArray.map fun (s, ns) => ((cmdAt f.co s).decl, s, ns)

/-- A merged theorem whose statement names `A.x`, while the other one names `B.x`, and no merge joins these two: for `rw` and `simp` they differ -/
def apart (gr : Std.HashMap Name Name) (w : W) (fs : Array File) (ps : Array (Name × Name)) : IO (Array String) := do
  let want := ps.foldl (fun (s : Std.HashSet Name) (a, b) => (s.insert a).insert b) {}
  let mut st : Std.HashMap Name (Array (File × Nat × Array Name)) := {}
  for f in fs do
    if f.co.any fun c => c.thm && want.contains c.decl then
      for (n, s, ns) in ← statements f want do st := st.alter n fun x => some ((x.getD #[]).push (f, s, ns))
  let mut out := #[]
  for (a, b) in ps do
    let some #[(f, s, x)] := st[a]? | continue
    let some #[(_, _, y)] := st[b]? | continue
    -- only definitions that Lean does not open by itself: an `abbrev` is seen through, a theorem is no part of a statement
    let closed := fun (c : Name) => (w.ents.getD c #[]).any fun e => e.dfn && e.old && (e.m ≥ fs.size || !(fs[e.m]!.co.any fun k => k.decl == c && Id.run do
      let t := fs[e.m]!.o; let mut i := tokAt t k.s
      while i < t.toks.size && !declWords.contains t.toks[i]!.t do
        if t.toks[i]!.t == "reducible" then return true
        i := i + 1
      return (t.toks.getD i default).t == "abbrev"))
    let no := fun (x y : Array Name) => x.filter fun c => !y.any fun d => c == d || rep gr c == rep gr d
    let u := no x y; let v := no y x
    for c in u do
      if let some d := v.find? fun d => (match c, d with | .str _ p, .str _ q => p == q | _, _ => false) && closed c && closed d then
        out := out.push ("\t".intercalate ["statement", w.mods[f.mod]!.name.toString, toString (lineOf f.o s + 1), "1", c.toString, b.toString, s!"{c},{d}", "none: these two are not merged", "", a.toString, ""]); break
  return out

def main (args : List String) : IO UInt32 := do
  let [job, outp] := args | throw (.userError "resolve JOB OUT")
  initSearchPath (← findSysroot)
  let t0 ← IO.monoMsNow
  let mut files := #[]; let mut mp : Goes := {}; let mut kept : Std.HashMap String (Array Name) := {}
  let mut gr : Std.HashMap Name Name := {}; let mut ps := #[]
  let addK := fun (k : Std.HashMap String (Array Name)) (n : String) => let n := nm n; match n with | .str _ s => k.alter s fun x => let x := x.getD #[]; some (if x.contains n then x else x.push n) | _ => k
  for l in ← IO.FS.lines job do
    match l.splitOn "\t" with
    | ["file", m, o, n, il] => files := files.push (nm m, o, n, il)
    | ["map", a, b] => ps := ps.push (nm a, nm b); mp := mp.insert (nm a, .anonymous) (nm b, .anonymous); kept := addK kept b
    | ["map", a, b, m, q] => ps := ps.push (nm a, nm b); mp := mp.insert (nm a, nm m) (nm b, nm q); kept := addK kept b
    | ["same", a, b] => let x := rep gr (nm a); let y := rep gr (nm b); if x != y then gr := gr.insert x y
    | ["kept", a] => kept := addK kept a
    | _ => pure ()
  let (w, fs) ← world files (mp.fold (fun s a b => (s.insert a.1).insert b.1) {})
  let w ← unsafe Runtime.markPersistent w
  let t1 ← IO.monoMsNow
  let changed : Std.HashSet Nat := fs.foldl (fun s f => if f.changed then s.insert f.mod else s) {}
  let all := (← IO.getEnv "ALL").isSome
  let todo := fs.filter fun f => all || f.changed || (let l := lvlOf w f.mod true; changed.any fun c => l.get! c != 0)
  let edges := newEdges w fs.size
  let ts ← (List.range 3).mapM fun j => IO.asTask (prio := .dedicated) do
    let mut r := #[]; let mut s : Stat := {}
    for h : i in [0:todo.size] do if i % 3 == j then
      let (o, x) ← check edges gr w mp kept fs.size todo[i]
      r := r ++ o; s := { refs := s.refs + x.refs, plain := s.plain + x.plain, dots := s.dots + x.dots, other := s.other + x.other, wrong := s.wrong + x.wrong, many := s.many + x.many, sample := s.sample ++ x.sample }
    return (r, s)
  let mut rows ← apart gr w fs ps; let mut smp := #[]; let mut n := (0,0,0,0,0,0)
  for t in ts do
    let (r, s) ← IO.ofExcept (← IO.wait t)
    rows := rows ++ r; smp := smp ++ s.sample; let (a,b,c,d,e,g) := n; n := (a+s.refs, b+s.plain, c+s.dots, d+s.other, e+s.wrong, g+s.many)
  IO.FS.writeFile outp ("\n".intercalate rows.toList ++ "\n")
  IO.FS.writeFile (outp ++ ".unsure") ("\n".intercalate smp.toList ++ "\n")
  let (a,b,c,d,e,g) := n
  IO.println s!"{fs.size} files, {changed.size} changed, {todo.size} looked at; {rows.size} findings; names {a}: plain {b} (several meanings {g}), behind a dot {c}, not in the text {d}, not understood {e}; load {t1-t0} ms, check {(← IO.monoMsNow)-t1} ms"
  return 0

import World
import Text
open Lean
/-! resolve JOB OUT: does every name in the new texts still mean what it meant? Nothing is compiled.
JOB, words apart by TAB: `file MODULE OLD NEW ILEAN` (NEW `-`: unchanged), `map GONE KEPT` (a merge), `kept NAME` (named by a new text). OUT: a row per finding. -/

structure Imp where
  m : Nat
  all : Bool
  exp : Bool
  deriving Inhabited
structure Ent where
  m : Nat
  old : Bool := true
  new : Bool := true
  prvO : Bool := false
  prvN : Bool := false
  prot : Bool := false
  dfn : Bool := false
  exposed : Bool := true
  po : Nat := 0       -- where its command starts, old and new text
  pn : Nat := 0
  th : UInt64 := 0     -- of a theorem: what it says
  deriving Inhabited
structure RMod where
  name : Name
  isMod : Bool
  io : Array Imp
  inn : Array Imp
  deriving Inhabited
structure File where
  mod : Nat
  name : String
  o : Txt
  n : Txt
  co : Array Cmd
  cn : Array Cmd
  changed : Bool
  ilean : String
  to : Std.HashMap Nat Nat        -- old token start -> new token start
  pair : Std.HashSet Nat          -- new tokens that replace one old one
  fresh : Array Nat               -- numbers of new tokens without an old one
  freshOld : Array Nat            -- places of old tokens without a new one
  deriving Inhabited
structure W where
  mods : Array RMod
  ix : Std.HashMap Name Nat
  ents : Std.HashMap Name (Array Ent)
  nss : Std.HashMap Name (Array (Nat × Bool × Bool))    -- module, old, new
  ali : Std.HashMap Name (Array (Nat × Name))
  tys : Std.HashMap Name Expr := {}     -- what the asked names say (old text)
structure Ctx where
  w : W
  me : Nat
  new : Bool
  lvl : ByteArray     -- 0 not there, 1 only inside, 2 also in public statements, +4: `import all`

def lvlOf (w : W) (me : Nat) (new : Bool) : ByteArray := Id.run do
  let root := w.mods[me]!
  let mut l := ByteArray.mk (.replicate w.mods.size 0)
  let mut st : Array (Imp × Bool × Bool) := (if new then root.inn else root.io).map fun i => (i, true, true)
  while st.size > 0 do
    let (i, all, exp) := st.back!; st := st.pop
    if !(i.exp || all) then continue
    let all := !root.isMod || (all && i.all); let exp := exp && i.exp
    let v : UInt8 := (if exp || !root.isMod then 2 else 1) + (if all && root.isMod then 4 else 0)
    let was := l.get! i.m
    if was != 0 && was % 4 ≥ v % 4 && was / 4 ≥ v / 4 then continue
    l := l.set! i.m (max (was % 4) (v % 4) + 4 * max (was / 4) (v / 4))
    let m := w.mods[i.m]!
    for j in (if new then m.inn else m.io) do st := st.push (j, all, exp)
  return l

def Ctx.hits (c : Ctx) (n : Name) (pos : Nat) (pub : Bool) : Array Ent :=
  match c.w.ents[n]? with
  | none => #[]
  | some es => es.filter fun e =>
    if e.m == c.me then (if c.new then e.new && e.pn ≤ pos && !(pub && e.prvN) else e.old && e.po ≤ pos && !(pub && e.prvO))
    else
      let l := c.lvl.get! e.m
      (if c.new then e.new else e.old) && l % 4 ≥ (if pub then 2 else 1) && (!(if c.new then e.prvN else e.prvO) || (l ≥ 4 && !pub))

def reserved (s : String) : Bool :=
  ["eq_def","eq_unfold","induct","induct_unfolding","fun_cases","fun_cases_unfolding","congr_simp","hinj","partial_correctness","fixpoint_induct","inj","injEq","sizeOf_spec","mutual_induct"].contains s || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit) || s.startsWith "congr_eq_"
def Ctx.has (c : Ctx) (n : Name) (pos : Nat) (pub : Bool) : Bool :=
  (c.hits n pos pub).size > 0 || (match n with | .str p s => reserved s && (c.hits p pos pub).size > 0 | _ => false)
def Ctx.isNs (c : Ctx) (n : Name) : Bool :=
  (c.w.nss.getD n #[]).any fun (m, o, nw) => (m == c.me || c.lvl.get! m != 0) && (if c.new then nw else o)

/-- as `ResolveName.resolveNamespace` -/
def Ctx.space (c : Ctx) (ns : Name) (ods : List OpenDecl) (id : Name) : List Name :=
  let rec up : Name → List Name
    | .str p s => if c.isNs (.str p s ++ id) then [.str p s ++ id] else up p
    | _ => let n := id.replacePrefix `_root_ .anonymous; if c.isNs n then [n] else []
  up ns ++ ods.filterMap fun | .simple n ex => if c.isNs (n ++ id) && !ex.contains id then some (n ++ id) else none | _ => none

variable (c : Ctx) (pos : Nat) (pub : Bool) in
/-- as `ResolveName.resolveGlobalName` -/
def Ctx.resolve (ns : Name) (ods : List OpenDecl) (id : Name) : List (Name × Nat) :=
  let al := fun (n : Name) (atom : Bool) => ((c.w.ali.getD n #[]).toList.filter fun (m, d) => (m == c.me || c.lvl.get! m != 0) && c.has d pos pub && !(atom && (c.hits d pos pub).any (·.prot))).map (·.2)
  let qual := fun (ns id : Name) => let n := ns ++ id; let h := c.hits n pos pub
    if (!id.isAtomic || !h.any (·.prot)) && c.has n pos pub then n :: al n id.isAtomic else al n id.isAtomic
  let rec up (id : Name) : Name → List Name
    | .str p s => match qual (.str p s) id with | [] => up id p | r => r
    | _ => []
  let rec loop (id : Name) (k : Nat) : List (Name × Nat) := match id with
    | .str p _ =>
      let done := fun (r : List Name) => r.eraseDups.map (·, k)
      match up id ns with
      | r@(_ :: _) => done r
      | [] =>
        let ex := id.replacePrefix `_root_ .anonymous
        if !id.isAtomic && c.has ex pos pub then [(ex, k)] else
        let r := if c.has id pos pub then [id] else []
        let r := ods.foldl (fun r o => match o with
          | .simple n exs => if exs.contains id then r else qual n id ++ r
          | .explicit a b => if a == id && c.has b pos pub then b :: r else if a.isPrefixOf id && c.has (id.replacePrefix a b) pos pub then id.replacePrefix a b :: r else r) r
        match al id id.isAtomic ++ r with
        | [] => loop p (k+1)
        | r => done r
    | _ => []
  loop id 0

/-- what an `open` gives; second: the names in brackets that are not there -/
def Ctx.opened (c : Ctx) (o : ROpen) (ods : List OpenDecl) : List OpenDecl × List (Name × Nat) := match o.raw with
  | .abs n ex => (.simple n ex :: ods, [])
  | .simple id ex => ((c.space o.ns ods id).foldl (fun r n => .simple n ex :: r) ods, if (c.space o.ns ods id).isEmpty then [(id, o.pos)] else [])
  | .explicit id ids =>
    let sp := c.space o.ns ods id
    ids.foldl (fun (r, bad) (a, b, p) => match sp.filter fun n => c.has (n ++ b) o.pos false with
      | [] => (r, (id ++ b, p) :: bad)
      | l => (l.foldl (fun r n => .explicit a (n ++ b) :: r) r, bad)) (if sp.isEmpty then (ods, [(id, o.pos)]) else (ods, []))

abbrev Memo := Std.HashMap Nat (List OpenDecl)
def Ctx.decls (c : Ctx) : List ROpen → StateM Memo (List OpenDecl)
  | [] => pure []
  | o :: r => do
    if let some x := (← get)[o.pos]? then return x
    let x := (c.opened o (← c.decls r)).1
    modify (·.insert o.pos x); return x
def Ctx.odsAt (c : Ctx) (k : Cmd) (p : Nat) : StateM Memo (List OpenDecl) := do
  let r ← c.decls k.opens
  return k.inner.foldl (fun r o => if o.pos < p && k.decl != .anonymous then (c.opened o r).1 else r) r

/-- the declaration's own name inside itself comes before all others -/
def selfCite (k : Cmd) (ns : Name) (id : Name) : Bool :=
  !k.decl.isAnonymous && if (`_root_).isPrefixOf id then id.replacePrefix `_root_ .anonymous == k.decl else Id.run do
    let mut p := ns
    let id := id.replacePrefix `_root_ .anonymous
    repeat
      if p ++ id == k.decl then return true
      if p.isAnonymous then break
      p := p.getPrefix
    return false

def cmdAt (cs : Array Cmd) (p : Nat) : Cmd := Id.run do
  let mut a := 0; let mut b := cs.size
  while a + 1 < b do
    let m := (a + b) / 2
    if cs[m]!.s ≤ p then a := m else b := m
  return cs.getD a { s := 0, e := 0, ns := .anonymous, opens := [] }

def align (o n : Txt) (so sn : String) : Std.HashMap Nat Nat × Std.HashSet Nat × Array Nat × Array Nat := Id.run do
  let mut to := {}; let mut pair := {}; let mut fresh := #[]; let mut gone := #[]
  let lo := (so.splitOn "\n").toArray; let ln := (sn.splitOn "\n").toArray
  let mut i := 0; let mut j := 0; let mut ho := #[]; let mut hn := #[]
  for (a, _) in (Diff.diff lo ln).push (.skip, "") do
    match a with
    | .delete => ho := ho.push i; i := i + 1
    | .insert => hn := hn.push j; j := j + 1
    | .skip =>
      if ho.size + hn.size > 0 then
        let tk := fun (x : Txt) (ls : Array Nat) => if ls.isEmpty then #[] else ((Array.range (tokAt x (x.lines.getD (ls.back!+1) x.cs.size))).extract (tokAt x x.lines[ls[0]!]!) (x.toks.size+1))
        let (a, b) := (tk o ho, tk n hn)
        let mut p := 0; let mut q := 0; let mut ds := #[]; let mut is := #[]
        for (z, _) in (Diff.diff (a.map (o.toks[·]!.t)) (b.map (n.toks[·]!.t))).push (.skip, "") do
          match z with
          | .delete => ds := ds.push a[p]!; p := p + 1
          | .insert => is := is.push b[q]!; q := q + 1
          | .skip =>
            if ds.size == 1 && is.size == 1 then to := to.insert o.toks[ds[0]!]!.s n.toks[is[0]!]!.s; pair := pair.insert n.toks[is[0]!]!.s
            else fresh := fresh ++ is; gone := gone ++ ds.map (o.toks[·]!.s)
            ds := #[]; is := #[]
            if p < a.size then to := to.insert o.toks[a[p]!]!.s n.toks[b[q]!]!.s
            p := p + 1; q := q + 1
        ho := #[]; hn := #[]
      if i < lo.size && j < ln.size then
        let s := o.lines[i]!; let s' := n.lines[j]!; let mut t := tokAt o s; let e := s + lo[i]!.length
        while t < o.toks.size && o.toks[t]!.s < e do to := to.insert o.toks[t]!.s (o.toks[t]!.s - s + s'); t := t + 1
      i := i + 1; j := j + 1
  return (to, pair, fresh, gone)

def headerOf (p : String) (s : String) : IO (Bool × Array Import) := do
  let (h, _, _) ← Parser.parseHeader (Parser.mkInputContext s p)
  return (Elab.HeaderSyntax.isModule h, Elab.headerToImports h)

def lastIs (n : Name) (s : String) : Bool := match n with | .str _ t => t == s | _ => false

/-- fields and constructors, read from the text -/
def fieldsOf (x : Txt) (c : Cmd) : List Name := Id.run do
  let a := tokAt x c.s; let b := tokAt x c.e; let mut kind := ""; let mut r := []; let mut on := false
  for i in [a:b] do
    let t := x.toks[i]!
    if kind == "" then
      if declWords.contains t.t then kind := t.t
      if kind != "" && !["structure","class","inductive"].contains kind then return []
    else if t.t == "where" then on := true; r := [c.decl ++ `mk, c.decl ++ `rec, c.decl ++ `casesOn]
    else if t.id && ((on && x.lines[lineOf x t.s]! + 2 == t.s) || (i > 0 && x.toks[i-1]!.t == "|")) then
      r := (c.decl ++ nm t.t) :: r
      let mut j := i+1
      while j < b && x.toks[j]!.id do r := (c.decl ++ nm x.toks[j]!.t) :: r; j := j+1
  return r

/-- the whole world: compiled modules (names before), then what the new texts change -/
def world (files : Array (Name × String × String × String)) (ask : Std.HashSet Name := {}) : IO (W × Array File) := do
  let mut ix : Std.HashMap Name Nat := {}; let mut mods : Array RMod := #[]; let mut fs : Array File := #[]
  let block := files.foldl (fun (s : Std.HashSet Name) f => s.insert f.1) {}
  let mut todo : Array (Name × Array Import × Array Import) := #[]
  for (m, o, n, il) in files do
    let so ← IO.FS.readFile o; let sn ← if n == "-" then pure so else IO.FS.readFile n
    let (im, io) ← headerOf o so; let (_, i2) ← headerOf n sn
    let ch := so != sn; let xo := lex so; let xn := if ch then lex sn else xo
    let co := commands xo im
    let (to, pair, fresh, gone) := if ch then align xo xn so sn else ({}, {}, #[], #[])
    fs := fs.push { mod := mods.size, name := o, o := xo, n := xn, co, cn := if ch then commands xn im else co, changed := ch, ilean := il, to, pair, fresh, freshOld := gone }
    ix := ix.insert m mods.size; mods := mods.push { name := m, isMod := im, io := #[], inn := #[] }; todo := todo.push (m, io, i2)
  let mut ents : Std.HashMap Name (Array Ent) := Std.HashMap.emptyWithCapacity 1500000
  let mut nss : Std.HashMap Name (Array (Nat × Bool × Bool)) := {}; let mut ali : Std.HashMap Name (Array (Nat × Name)) := {}; let mut tys : Std.HashMap Name Expr := {}
  let mut q := 0
  while q < todo.size do
    let (m, io, i2) := todo[q]!
    let add := fun (is : Array Import) (st : Std.HashMap Name Nat × Array RMod × Array (Name × Array Import × Array Import) × Array Imp) => is.foldl (fun (ix, mods, todo, r) i =>
      match ix[i.module]? with
      | some k => (ix, mods, todo, r.push ⟨k, i.importAll, i.isExported⟩)
      | none => (ix.insert i.module mods.size, mods.push { name := i.module, isMod := false, io := #[], inn := #[] }, todo.push (i.module, #[], #[]), r.push ⟨mods.size, i.importAll, i.isExported⟩)) st
    let ps ← try partsOf m catch _ => pure #[]
    if ps.isEmpty then
      -- no compiled file: what the text itself says
      IO.eprintln s!"no compiled file: {m}"
      let (ix', mods', todo', ro) := add io (ix, mods, todo, #[]); ix := ix'; mods := mods'; todo := todo'
      let (ix', mods', todo', rn) := add i2 (ix, mods, todo, #[]); ix := ix'; mods := mods'; todo := todo'
      mods := mods.modify q fun x => { x with io := ro, inn := rn }
      if h : q < fs.size then
        let f := fs[q]; let mo := mods[q]!.isMod
        for (cs, isNew) in [(f.co, false), (f.cn, true)] do
          for c in cs do
            let mut a := c.ns
            while !a.isAnonymous do
              nss := nss.alter a fun x => let x := x.getD #[]; some (match x.back? with | some (m', o, nw) => if m' == q then x.pop.push (q, o || !isNew, nw || isNew) else x.push (q, !isNew, isNew) | none => #[(q, !isNew, isNew)])
              a := a.getPrefix
            if c.decl == .anonymous then continue
            let hid := if mo then !c.pub else c.prv
            for n in c.decl :: (fieldsOf (if isNew then f.n else f.o) c) do
              ents := ents.alter n fun x => let x := x.getD #[]; some (match (if isNew then x.findIdx? (·.m == q) else none) with
                | some i => x.modify i fun e => { e with new := true, prvN := hid, pn := c.s }
                | none => x.push { m := q, old := !isNew, new := isNew, prvO := hid, prvN := hid, po := c.s, pn := c.s })
      q := q + 1; continue
    let some (d, _) := ps.back? | continue
    let (io, i2) := if block.contains m then (io, i2) else (d.imports, d.imports)
    let (ix', mods', todo', ro) := add io (ix, mods, todo, #[]); ix := ix'; mods := mods'; todo := todo'
    let (ix', mods', todo', rn) := add i2 (ix, mods, todo, #[]); ix := ix'; mods := mods'; todo := todo'
    mods := mods.modify q fun x => { x with isMod := d.isModule, io := ro, inn := rn }
    let mut prot : NameSet := {}; let mut rng : Std.HashMap Name Nat := {}
    for (n, es) in d.entries do
      if lastIs n "protectedExt" then for e in es do prot := prot.insert (unsafe unsafeCast e)
      if lastIs n "aliasExtension" then for e in es do let (a, b) : Name × Name := unsafe unsafeCast e; ali := ali.alter a fun x => some ((x.getD #[]).push (q, b))
      if lastIs n "namespacesExt" && !block.contains m then for e in es do let a : Name := unsafe unsafeCast e; nss := nss.alter a fun x => some ((x.getD #[]).push (q, true, true))
      if lastIs n "declRangeExt" && block.contains m then for e in es do let (a, b) : Name × DeclarationRanges := unsafe unsafeCast e; rng := rng.insert a (b.range.pos.line - 1)
    let d0 := match ps[0]? with | some x => x.1 | none => d
    let bodies : Std.HashSet Name := if !d.isModule then {} else d0.constNames.size.fold (fun i _ s => match d0.constants[i]? with | some (.defnInfo v) => s.insert v.name | some (.inductInfo v) => s.insert v.name | _ => s) {}
    let own := if q < fs.size then some fs[q]! else none
    -- the commands of the new text by name; a line of the old text to its line in the new one
    let mut news : Std.HashMap Name (Array Cmd) := {}; let mut olds : Std.HashSet Name := {}
    if let some f := own then
      if f.changed then
        for c in f.cn do if c.decl != .anonymous then news := news.alter c.decl fun x => some ((x.getD #[]).push c)
      for c in f.co do if c.decl != .anonymous then olds := olds.insert c.decl
    let mut had : NameSet := {}
    for h : i in [0:d.constNames.size] do
      let n := d.constNames[i]; let u := privateToUserName n; let prv := isPrivateName n
      if own.isSome && ask.contains u then if let some c := d.constants[i]? then tys := tys.insert u c.type
      if own.isNone && (prv || n.hasMacroScopes) then continue
      let dfn := match d.constants[i]? with | some (.defnInfo _) => true | _ => false
      let mut e : Ent := { m := q, prvO := prv, prvN := prv, prot := prot.contains n, dfn, exposed := !d.isModule || bodies.contains n, th := match d.constants[i]? with | some (.thmInfo v) => if own.isSome then mixHash (hash v.levelParams) v.type.hash ||| 1 else 0 | _ => 0 }
      if let some f := own then
        let mut a := n; let mut l := none
        while l.isNone && !a.isAnonymous do l := rng[a]?; a := a.getPrefix
        let p := f.o.lines.getD (l.getD 0) 0
        let c := cmdAt f.co (p + 1)       -- the command that made it
        e := { e with po := c.s, pn := c.s }
        if f.changed then
          let base := c.decl
          if base == .anonymous then
            -- without a name of its own: there as long as its first word that stays
            let t := f.o.toks[tokAt f.o c.s]!.s
            e := match f.to[t]? with | some z => { e with pn := (cmdAt f.cn z).s } | none => { e with new := false }
          else match news[base]? with
            | none => e := { e with new := false }
            | some cs =>
                let x := cs.back!
                e := { e with pn := x.s, prvN := if prv != x.prv && c.prv == x.prv then prv else if mods[q]!.isMod then !x.pub else x.prv }
                -- opened by the plan: `@[expose]` on it, or it was private and now stands in such a section
                if e.dfn && !e.exposed then
                  let k := tokAt f.n x.s; let own := (List.range 12).any fun i => let t := f.n.toks.getD (k+i) default; t.s < x.sig && t.t == "expose"
                  if own || (c.prv && !x.prv && f.n.toks.any (·.t == "expose")) then e := { e with exposed := true }
      had := had.insert u
      ents := ents.alter u fun x => some ((x.getD #[]).push e)
      if own.isSome && !prv then     -- private names make no namespace
        let mut a := u.getPrefix; let mut k := 0
        while !a.isAnonymous && k < 40 do
          nss := nss.alter a fun x => let x := x.getD #[]; some (match x.back? with | some (m', o, nw) => if m' == q then x.pop.push (q, o, nw || e.new) else x.push (q, true, e.new) | none => #[(q, true, e.new)])
          a := a.getPrefix; k := k + 1
    if let some f := own then
      for (cs, isNew) in [(f.co, false), (f.cn, true)] do
        for c in cs do
          let tx := if isNew then f.n else f.o; let k0 := tokAt tx c.s
          if (tx.toks.getD k0 default).t == "p2m_ns" then
            let a := nm ((tx.toks.getD (k0+1) default).t.drop 1).toString
            nss := nss.alter a fun x => some ((x.getD #[]).push (q, !isNew, isNew))
          if c.decl != .anonymous && isNew && !olds.contains c.decl && f.changed then
            ents := ents.alter c.decl fun x => some ((x.getD #[]).push { m := q, old := false, prvN := if mods[q]!.isMod then !c.pub else c.prv, pn := c.s, exposed := !d.isModule })
          let mut a := c.ns
          while !a.isAnonymous do
            nss := nss.alter a fun x => let x := x.getD #[]; some (match x.back? with | some (m', o, nw) => if m' == q then x.pop.push (q, o || !isNew, nw || isNew) else x.push (q, !isNew, isNew) | none => #[(q, !isNew, isNew)])
            a := a.getPrefix
    q := q + 1
  return ({ mods, ix, ents, nss, ali, tys }, fs)

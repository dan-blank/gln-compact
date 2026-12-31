import Lean
open Lean
/-! The text of a file: words, commands, scopes. Places are numbers of characters. -/

structure Tok where
  s : Nat
  e : Nat
  t : String
  id : Bool        -- an identifier (dots inside)
  dot : Bool       -- a `.` directly in front: `(..).foo`, `.foo`
  deriving Inhabited

structure Txt where
  cs : Array Char
  lines : Array Nat      -- where each line starts
  toks : Array Tok
  deriving Inhabited

def Txt.str (x : Txt) (a b : Nat) : String := String.ofList (x.cs.extract a b).toList

partial def lex (s : String) : Txt := Id.run do
  let cs := s.toList.toArray; let n := cs.size
  let mut lines := #[0]
  for h : i in [0:n] do if cs[i] == '\n' then lines := lines.push (i+1)
  let g := fun i => cs.getD i '\n'
  let mut i := 0; let mut toks := #[]
  while i < n do
    let c := g i
    if c.isWhitespace then i := i + 1
    else if c == '-' && g (i+1) == '-' then while i < n && g i != '\n' do i := i + 1
    else if c == '/' && g (i+1) == '-' then
      let mut d := 1; i := i + 2
      while i < n && d > 0 do
        if g i == '-' && g (i+1) == '/' then d := d - 1; i := i + 2
        else if g i == '/' && g (i+1) == '-' then d := d + 1; i := i + 2
        else i := i + 1
    else if c == '"' then
      let a := i; i := i + 1
      while i < n && g i != '"' do i := i + (if g i == '\\' then 2 else 1)
      i := i + 1
      -- this project has commands whose names stand in quotes
      if toks.size > 0 && toks.back!.t.startsWith "p2m_" || toks.size > 1 && toks.back!.t.startsWith "\"" && toks[toks.size-2]!.t.startsWith "p2m_" then
        toks := toks.push { s := a, e := i, t := String.ofList (cs.extract a (i-1)).toList, id := false, dot := false }
    else if c == '\'' && g (i+2) == '\'' && g (i+1) != '\\' then i := i + 3
    else if isIdFirst c || (c == '«') then
      let a := i
      let mut go := true
      while go do
        if g i == '«' then
          while i < n && g i != '»' do i := i + 1
          i := i + 1
        else while i < n && isIdRest (g i) do i := i + 1
        if g i == '.' && (isIdFirst (g (i+1)) || g (i+1) == '«') then i := i + 1 else go := false
      toks := toks.push { s := a, e := i, t := String.ofList (cs.extract a i).toList, id := true, dot := a > 0 && g (a-1) == '.' }
    else if c.isDigit then
      let a := i
      while i < n && (g i).isAlphanum do i := i + 1
      toks := toks.push { s := a, e := i, t := String.ofList (cs.extract a i).toList, id := false, dot := false }
    else
      let two := if c == ':' && g (i+1) == '=' then 2 else 1
      toks := toks.push { s := i, e := i+two, t := String.ofList (cs.extract i (i+two)).toList, id := false, dot := false }
      i := i + two
  return { cs, lines, toks }

def lineOf (x : Txt) (p : Nat) : Nat := Id.run do   -- from 0
  let mut a := 0; let mut b := x.lines.size
  while a + 1 < b do
    let m := (a + b) / 2
    if x.lines[m]! ≤ p then a := m else b := m
  return a

/-- place of a language server position (UTF-16 columns) -/
def lspPos (x : Txt) (l c : Nat) : Nat := Id.run do
  let mut p := x.lines.getD l x.cs.size; let mut k := 0
  while k < c do
    k := k + (if (x.cs.getD p ' ').val ≥ 0x10000 then 2 else 1); p := p + 1
  return p

/-- first token that starts at or after p -/
def tokAt (x : Txt) (p : Nat) : Nat := Id.run do
  let mut a := 0; let mut b := x.toks.size
  while a < b do
    let m := (a + b) / 2
    if x.toks[m]!.s < p then a := m + 1 else b := m
  return a

inductive Raw where
  | simple (ns : Name) (except : List Name)
  | abs (ns : Name) (except : List Name)     -- exactly this one
  | explicit (ns : Name) (ids : List (Name × Name × Nat))     -- short, there, place
  deriving Inhabited

structure ROpen where
  pos : Nat
  ns : Name
  raw : Raw
  deriving Inhabited

structure Cmd where
  s : Nat
  e : Nat
  ns : Name                 -- with the front part of the declared name
  opens : List ROpen        -- innermost first
  inner : Array ROpen := #[]
  decl : Name := .anonymous   -- full name
  prv : Bool := false
  thm : Bool := false
  pub : Bool := false       -- seen by other files (`module` files)
  sig : Nat := 0            -- end of the statement
  deriving Inhabited

def cmdWords : Std.HashSet String := .ofList ["theorem","lemma","def","abbrev","instance","structure","class","inductive","opaque","axiom","example","namespace","section","end","open","variable","universe","set_option","attribute","private","protected","noncomputable","public","nonrec","unsafe","partial","local","scoped","notation","include","omit","mutual","deriving","macro","macro_rules","syntax","elab","export","alias","irreducible_def","infixl","infixr","infix","prefix","postfix","initialize","suppress_compilation","assert_not_exists","meta","import","module","run_cmd","simproc","add_decl_doc","variables","declare_syntax_cat","proof_wanted","p2m_open","p2m_ns","p2m_export","p2m_export_all","p2m_open_scoped","p2m_alias","p2m_reactivate"]
def declWords : Std.HashSet String := .ofList ["theorem","lemma","def","abbrev","instance","structure","class","inductive","opaque","axiom","alias","irreducible_def"]
def modWords : Std.HashSet String := .ofList ["private","protected","noncomputable","public","nonrec","unsafe","partial","meta","local","scoped"]

def nm (s : String) : Name := s.toName
def comps (n : Name) : Nat := n.getNumParts

/-- `open` from token i (behind the word) up to token j -/
partial def readOpen (x : Txt) (i j : Nat) (ns : Name) : Array ROpen := Id.run do
  let t := fun k => if k < j then x.toks[k]!.t else ""
  if t i == "scoped" then return #[]
  if (t i).startsWith "\"" then
    return (((((t i).drop 1).toString.splitOn " ").filter (· != "")).map fun w => let ps := w.splitOn "~"; { pos := x.toks[i]!.s, ns, raw := .abs (nm ps.head!) ((ps.drop 1).map nm) }).toArray.mapIdx fun k (r : ROpen) => { r with pos := r.pos + k }
  for k in [i+1:j] do if t k == "open" then return readOpen x i k ns ++ readOpen x (k+1) j ns
  let p := x.toks[i]!.s
  if t (i+1) == "(" then
    let mut ids := []; let mut k := i+2
    while k < j && t k != ")" do
      ids := (nm (t k), nm (t k), x.toks[k]!.s) :: ids; k := k + 1
    return #[{ pos := p, ns, raw := .explicit (nm (t i)) ids.reverse }]
  if t (i+1) == "hiding" then return #[{ pos := p, ns, raw := .simple (nm (t i)) ((List.range (j-i-2)).map fun k => nm (t (i+2+k))) }]
  if t (i+1) == "renaming" then
    let mut ids := []; let mut k := i+2
    while k+2 < j do
      ids := (nm (t (k+2)), nm (t k), x.toks[k]!.s) :: ids; k := k + 4
    return #[{ pos := p, ns, raw := .explicit (nm (t i)) ids.reverse }]
  let mut r := #[]
  for k in [i:j] do if x.toks[k]!.id then r := r.push { pos := x.toks[k]!.s, ns, raw := .simple (nm (t k)) [] }
  return r

structure Frame where
  ns : Name
  opens : List ROpen
  pub : Bool
  deriving Inhabited

/-- the commands with their scopes; a command starts with a known word in column 0 (or behind `in`) -/
partial def commands (x : Txt) (isModule : Bool) : Array Cmd := Id.run do
  let col0 := fun (k : Nat) => let p := x.toks[k]!.s; p == 0 || x.cs[p-1]! == '\n'
  let n := x.toks.size
  let isStart := fun (k : Nat) => col0 k && (cmdWords.contains x.toks[k]!.t || x.toks[k]!.t == "@" || x.toks[k]!.t == "#")
  let mut heads := #[]
  for k in [0:n] do
    -- several short commands on one line
    if heads.size > 0 && !col0 k && cmdWords.contains x.toks[k]!.t && (let h := heads.back!; h < k && ["namespace","end","section","open","universe","p2m_export","p2m_ns","p2m_alias","p2m_open","p2m_export_all","p2m_open_scoped"].contains x.toks[h]!.t
        && (List.range (k-h-1)).all fun i => let t := x.toks[h+1+i]!; t.t != "in" && (t.id && !cmdWords.contains t.t || t.t.startsWith "\"")) then heads := heads.push k; continue
    if isStart k && !(k > 0 && (x.toks[k-1]!.t == "]" || modWords.contains x.toks[k-1]!.t) && heads.size > 0 && Id.run do
        -- attributes and modifiers belong to the word behind them
        let h := heads.back!
        let mut q := h; let mut only := true
        while q < k && only do
          if x.toks[q]!.t == "@" then
            let mut d := 0; q := q + 1
            repeat
              if q ≥ k then break
              if x.toks[q]!.t == "[" then d := d + 1
              if x.toks[q]!.t == "]" then d := d - 1
              q := q + 1
              if d == 0 then break
          else if modWords.contains x.toks[q]!.t then q := q + 1
          else only := false
        return only) then heads := heads.push k
  let expo := x.toks.any (·.t == "expose")
  let mut st : List Frame := [{ ns := .anonymous, opens := [], pub := !isModule }]
  let mut out := #[]; let mut pend : List ROpen := []; let mut pstart : Option Nat := none
  for h : hi in [0:heads.size] do
    let mut k := heads[hi]; let stop := heads.getD (hi+1) n
    let f := st.head!
    -- `X in` in front of the command itself, several times
    let mut go := true
    while go do
      go := false
      if ["open","p2m_open","p2m_open_scoped","set_option","variable","omit","include","attribute"].contains x.toks[k]!.t then
        let mut j := k+1; let mut d : Int := 0
        while j < stop && !(d == 0 && x.toks[j]!.t == "in") do
          if ["(","[","{"].contains x.toks[j]!.t then d := d + 1
          if [")","]","}"].contains x.toks[j]!.t then d := d - 1
          j := j + 1
        if j < stop then
          if x.toks[k]!.t == "open" || x.toks[k]!.t == "p2m_open" then pend := (readOpen x (k+1) j f.ns).toList.reverse ++ pend
          if pstart.isNone then pstart := some x.toks[k]!.s
          k := j + 1; go := k < stop
    if k ≥ stop then continue     -- the command stands behind the next head
    let s := pstart.getD x.toks[k]!.s; let e := if stop < n then x.toks[stop]!.s else x.cs.size
    let opens := pend ++ f.opens
    pend := []; pstart := none
    let mut c : Cmd := { s, e, ns := f.ns, opens, sig := e, pub := f.pub }
    let w := x.toks[k]!.t
    if w == "open" || w == "p2m_open" then
      let os := readOpen x (k+1) stop f.ns
      c := { c with inner := os }
      st := { f with opens := os.toList.reverse ++ f.opens } :: st.tail!
    else if w == "end" then
      let m := if k+1 < stop then comps (nm x.toks[k+1]!.t) else 1
      st := if st.length > m then st.drop m else [st.getLast!]
    else
      -- attributes and modifiers
      let mut q := k; let mut prv := false; let mut pub := f.pub; let mut mod_ := true
      while mod_ && q < stop do
        let t := x.toks[q]!.t
        if t == "@" then
          let mut d := 0; q := q + 1
          repeat
            if q ≥ stop then break
            if x.toks[q]!.t == "[" then d := d + 1
            if x.toks[q]!.t == "]" then d := d - 1
            q := q + 1
            if d == 0 then break
        else if modWords.contains t then
          if t == "private" then prv := true; pub := false
          if t == "public" then pub := true
          q := q + 1
        else mod_ := false
      let t := if q < stop then x.toks[q]!.t else ""
      if t == "namespace" then
        for p in (nm x.toks[q+1]!.t).components do st := { st.head! with ns := st.head!.ns ++ p } :: st
      else if t == "section" then
        for _ in [0:max 1 (if q+1 < stop then comps (nm x.toks[q+1]!.t) else 1)] do st := { st.head! with pub } :: st
      else if t == "mutual" then st := st.head! :: st
      else if declWords.contains t then
        q := q + 1
        if t == "class" && q < stop && x.toks[q]!.t == "inductive" then q := q + 1
        if q < stop && x.toks[q]!.id then
          let d := nm x.toks[q]!.t
          let full := if (`_root_).isPrefixOf d then d.replacePrefix `_root_ .anonymous else f.ns ++ d
          c := { c with decl := full, ns := if (`_root_).isPrefixOf d then f.ns else f.ns ++ d.getPrefix }
        let mut d : Int := 0; let mut j := q
        while j < stop do
          let u := x.toks[j]!.t
          if ["(","[","{","⟨","⦃"].contains u then d := d + 1
          if [")","]","}","⟩","⦄"].contains u then d := d - 1
          if d == 0 && (u == ":=" || u == "where") then break
          if u == "open" && j > q then pure ()
          j := j + 1
        c := { c with prv, pub, thm := t == "theorem" || t == "lemma", sig := if j < stop then x.toks[j]!.s else e }
        -- the inside of these is open to other files, so only publicly imported names count, up to the first `by`
        if pub && isModule && (["abbrev","instance","structure","class","inductive"].contains t || t == "def" && expo) then
          let mut y := j
          while y < stop && x.toks[y]!.t != "by" do y := y + 1
          c := { c with sig := if y < stop then x.toks[y]!.s else e }
        for y in [j:stop] do if x.toks[y]!.t == "open" then
          let mut z := y+1
          while z < stop && x.toks[z]!.t != "in" do z := z + 1
          if z < stop && y+1 < z then c := { c with inner := c.inner ++ readOpen x (y+1) z c.ns }
    out := out.push c
  return out

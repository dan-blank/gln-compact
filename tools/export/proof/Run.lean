/- Runs the rule of `Plan.lean`, compiled, on the cases that `export random` writes. stdin: a case per line, as numbers; stdout: per case its number, `yes` or `no`,
the alarms and the branches reached, then what the plan makes: `name:new name:deleted:what it mentions afterwards`. -/
import Plan
open Plans Term

abbrev P := StateM (List Nat)
def num : P Nat := modifyGet fun | [] => (0, []) | x :: r => (x, r)
instance : Inhabited Term := ⟨var 0⟩
partial def term : P Term := do
  match ← num with
  | 0 => return var (← num) | 1 => return sort (← num) | 2 => return const (← num)
  | 3 => return app (← term) (← term) | 4 => return lam (← term) (← term) | _ => return pi (← term) (← term)
def list {α} (one : P α) : P (List α) := do (List.range (← num)).mapM fun _ => one
def decl : P Decl := do match ← num with | 0 => return .ax (← term) | 1 => return .df (← term) (← term) | _ => return .th (← term) (← term)
def two : P (Nat × Nat) := return (← num, ← num)
structure Case where (id : Nat) (E : Env) (F : Files) (frozen : List Nat) (p : Plan)
def case : P Case := do
  let id ← num
  let ds ← list decl
  let E := (ds.zipIdx.map fun (d, i) => (i, d)).reverse
  let imports ← list two
  let place := (← list two).zipIdx.map fun (x, i) => (i, x)
  let frozen ← list num
  return ⟨id, E, ⟨place, imports⟩, frozen, { into := ← list two, cites := ← list two, moved := ← list two, drop := ← list num }⟩

/-- Which part of a test fired, and which rows an accepted plan has. -/
def branches (c : Case) : List (String × Bool) :=
  let p := c.p; let E := c.E; let N := p.after E; let a := alarms p c.frozen c.F E
  let goes := p.links.map (·.1) ++ p.drop
  let changed := p.cites.map (·.1) ++ p.moved.map (·.1)
  let both := p.links.filterMap fun r => match find E r.1, find E r.2 with | some d, some d' => some (d, d'.map p.new) | _, _ => none
  let E' : Env := E.map fun r => (r.1, r.2.map p.new)
  let cone := cone E c.frozen
  let cert := certified p c.frozen c.F E (p.sorted E).2
  let any := (p.links ++ p.cites).map fun r => p.new r.2
  let kinds := fun (d d' : Decl) => match d, d' with | .ax _, .ax _ | .ax _, .th .. | .th .., .th .. | .df .., .df .. => true | _, _ => false
  [("unknown", a.unknown), ("twice", a.twice), ("gone", a.gone), ("differ", a.differ), ("deleted", a.deleted), ("circle", a.circle), ("files", a.files), ("frozen", a.frozen),
   ("not-certified", !cert), ("no-alarm-not-certified", !a.any && !cert), ("alarm-but-certified", a.any && cert),
   ("unknown:row", !((p.links ++ p.cites).all fun r => has E r.1 && has E r.2)), ("unknown:drop", !p.drop.all (has E)),
   ("twice:goes", dup goes), ("twice:changed", dup changed), ("twice:both", changed.any goes.contains),
   ("gone:merged", any.any fun b => p.new b != b), ("gone:deleted", any.any p.drop.contains), ("row-circle", p.links.any fun r => p.new r.1 == r.1),
   ("differ:kind", both.any fun (d, d') => !kinds d d'), ("differ:statement", both.any fun (d, d') => kinds d d' && d'.type ≠ d.type.map p.new),
   ("differ:value", both.any fun (d, d') => match d, d' with | .df _ v, .df _ v' => v' ≠ v.map p.new | _, _ => false),
   ("differ:axiom-as-proof", p.moved.any fun r => isKind E Decl.isAx r.2 && !isKind E Decl.isAx r.1),
   ("differ:cite-kind", p.cites.any fun r => has E r.1 && has E r.2 && !(isKind E Decl.isTh r.1 && isKind E Decl.isTh r.2)),
   ("differ:cite-statement", p.cites.any fun r => isKind E Decl.isTh r.1 && isKind E Decl.isTh r.2 && (find E' r.1).any fun d => !cites E' d.type r.2),
   ("deleted:statement", N.any fun r => r.2.type.names.any p.drop.contains), ("deleted:value", N.any fun r => r.2.names.any p.drop.contains && !r.2.type.names.any p.drop.contains),
   ("files:line", !inFile c.F p N), ("files:circle", !acyclic (needs c.F p N)),
   ("frozen:missing", cone.any fun c => !has E c), ("frozen:merged", cone.any fun c => p.new c != c), ("frozen:deleted", cone.any p.drop.contains),
   ("frozen:changed", cone.any fun c => changed.contains c && !isKind E Decl.isTh c),
   ("ok:into", !a.any && !p.into.isEmpty), ("ok:axiom-into-theorem", !a.any && both.any fun (d, d') => d.isAx && d'.isTh), ("ok:two-steps", !a.any && p.links.any fun r => p.new r.2 != r.2),
   ("ok:cites", !a.any && !p.cites.isEmpty), ("ok:cites-unfolded", !a.any && p.cites.any fun r => (find E' r.1).map Decl.type != (find E' r.2).map Decl.type),
   ("ok:moved", !a.any && !p.moved.isEmpty), ("ok:drop", !a.any && !p.drop.isEmpty), ("ok:drop-used-before", !a.any && E.any fun r => p.stays r.1 && r.2.names.any p.drop.contains),
   ("ok:frozen", !a.any && !c.frozen.isEmpty),
   ("ok:frozen-new-proof", !a.any && cone.any changed.contains), ("ok:three-kinds", !a.any && 3 ≤ ([!p.into.isEmpty, !p.cites.isEmpty, !p.moved.isEmpty, !p.drop.isEmpty].filter id).length)]

def made (c : Case) : String :=
  let N := c.p.after c.E
  " ".intercalate <| c.E.reverse.map fun r => let n := r.1
    s!"{n}:{c.p.new n}:{if c.p.drop.contains n then 1 else 0}:" ++ ",".intercalate ((((find N n).map Decl.names).getD []).eraseDups.mergeSort.map toString)

partial def loop (h o : IO.FS.Stream) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return
  let (c, rest) := case.run ((l.trimAscii.toString.splitOn " ").map (·.toNat!))
  unless rest.isEmpty do throw (IO.userError s!"case {c.id}: numbers left over")
  let b := (branches c).filter (·.2) |>.map (·.1)
  o.putStrLn s!"{c.id}\t{if accepts c.p c.frozen c.F c.E then "yes" else "no"}\t{" ".intercalate b}\t{made c}"
  loop h o
def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout)

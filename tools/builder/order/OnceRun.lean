/- `table`: the rule on every input, as a line of 0/1 and the action. `runs`: histories on stdin, one a line, as numbers:
files, passes, then per pass: old, only, and per file: text, how many imports, the imports. Out: per pass the outcomes and what was compiled. -/
import Once
open Once
def name : Action → String | .keep => "keep" | .take => "take" | .leave => "leave" | .wait => "wait" | .compile => "compile" | .skip => "skip"
def st : State → String | .ok => "ok" | .old => "old" | .error => "error" | .needs => "needs" | .owed => "owed"
def bit (n i : Nat) : Bool := (n >>> i) % 2 == 1
def table : IO Unit := do
  for c in [false, true] do for b in [0:32] do for n in [0:512] do
    let below := ([State.ok, .old, .error, .needs, .owed].zipIdx.filter fun x => bit b x.2).map (·.1)
    let x : Facts := { old := bit n 0, stop := bit n 1, owing := bit n 2, only := bit n 3, skip := bit n 4, below, fits := bit n 5, same := bit n 6, lent := bit n 7, stored := bit n 8 }
    IO.println s!"{if c then 1 else 0} {b} {n} {name (next c x)}"
def fails : Key → Bool | .mk t ks => (t % 100 / 10 + (ks.map fun | .mk u _ => u % 100 / 10).sum) % 7 == 0
def faceOf (t : Nat) : Nat := t / 10 * 10
abbrev P := StateM (List Nat)
def num : P Nat := modifyGet fun | [] => (0, []) | x :: r => (x, r)
/-- Files come in the order of their numbers, imports are smaller. -/
def src (rows : Array (Nat × List Nat)) : Src where
  text f := (rows[f]?.getD (0, [])).1
  imp f := (rows[f]?.getD (0, [])).2.filter (· < f)
  rank f := f
  low f i h := by simpa using (List.mem_filter.1 h).2
def history : P (List String) := do
  let n ← num; let k ← num; let mut now := empty; let mut out := []
  for _ in [0:k] do
    let old ← num; let only ← num; let mut rows := #[]
    for _ in [0:n] do
      let t ← num; let c ← num; let mut is := []
      for _ in [0:c] do is := is ++ [← num]
      rows := rows.push (t + 100 * ((is.map (2 ^ ·)).sum + 1024 * rows.size), is)   -- the imports are part of the text, and so is the name of the file
    now := { now with log := [], d := { now.d with store := [] } }
    now := pass faceOf { old := old == 1, only := only == 1 } fails (src rows) (List.range n) now
    let c := (now.log.map (·.1)).mergeSort
    out := out ++ [" ".intercalate ((List.range n).map fun f => st (now.st f)) ++ " | " ++ " ".intercalate (c.map toString)]
  return out
partial def runs (h : IO.FS.Stream) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return
  IO.println ("\t".intercalate (history.run ((l.trimAscii.toString.splitOn " ").map (·.toNat!))).1)
  runs h
def main (a : List String) : IO Unit := do if a == ["table"] then table else runs (← IO.getStdin)

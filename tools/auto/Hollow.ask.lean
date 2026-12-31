import Lean
open Lean
/-- For each `.olean` in the file: what it holds for others: number of constants, and every extension with entries. -/
unsafe def main (a : List String) : IO Unit := do
  for l in (← IO.FS.lines a.head!) do
    try
      let (d, _) ← readModuleData l
      let e := d.entries.filter (·.2.size > 0) |>.map fun x => s!"{x.1}:{x.2.size}"
      let c := d.constNames.map toString
      IO.println s!"{l}\t{d.constNames.size}\t{" ".intercalate e.toList}\t{" ".intercalate (c.toList.take 6)}"
    catch _ => IO.println s!"{l}\tmissing"

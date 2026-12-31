import Rows
/-! `check INPUT TABLE`: do the lines of TABLE (fate, cause, row) have the rows of INPUT, each once? Exit 0: yes, with the four numbers. -/
open Rows

def main (args : List String) : IO UInt32 := do
  let [a, b] := args | IO.eprintln "check INPUT TABLE"; return 2
  let input := (← IO.FS.lines a).toList
  let table := (← IO.FS.lines b).toList
  match check input table with
  | some ls =>
    IO.println s!"{input.length} rows: {count .done ls} done, {count .back ls} put back, {count .alone ls} left alone, {count .unfit ls} do not fit"
    return 0
  | none => IO.println s!"NO: {input.length} rows went in, the table has {table.length} lines and they are not these rows, each once"; return 1

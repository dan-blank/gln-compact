/- The checker of `export order held` as a program: `held TABLE REASONS TEXTS`. Exit 0 only for a yes to both. -/
import Hold
open Struct.Hold
def word (b : ByteArray) (i : Nat) : Nat :=
  ((b.get! (4*i)).toUInt32 ||| (b.get! (4*i+1)).toUInt32 <<< 8 ||| (b.get! (4*i+2)).toUInt32 <<< 16 ||| (b.get! (4*i+3)).toUInt32 <<< 24).toNat
/-- n, m, k; start (m+1), ask (k), to (m), why (n), rank (n). -/
def read (b : ByteArray) : Tab × Nat :=
  let n := word b 0; let m := word b 1; let k := word b 2; let o1 := 3 + m + 1; let o2 := o1 + k; let o3 := o2 + m; let o4 := o3 + n
  ({ n, m, start := fun i => word b (3 + i), ask := fun i => word b (o1 + i), to_ := fun i => word b (o2 + i), why := fun i => word b (o3 + i), rank := fun i => word b (o4 + i) }, 4 * (o4 + n))
def parts (s : String) : List String := if s == "" then [] else s.splitOn "."
/-- Whether the bytes of `w` stand in the text at `a`. -/
def stands (t : ByteArray) (a : Nat) (w : String) : Bool := let u := w.toUTF8; a + u.size ≤ t.size && (List.range u.size).all fun i => t.get! (a + i) == u.get! i
/-- FILE, byte, what is written there, full name, before, path, namespace around, FILE byte of the `open`, what it opens. -/
partial def rows (h : IO.FS.Handle) (texts : String) (file : String) (text : ByteArray) (yes no : Nat) : IO (Nat × Nat) := do
  let l ← h.getLine; if l == "" then return (yes, no)
  match (l.dropEndWhile (· == '\n')).toString.splitOn "\t" with
  | [f, at_, written, name, rest, path, space, line, y] =>
    let text ← if f == file then pure text else IO.FS.readBinFile s!"{texts}/{f}"
    let ok := stands text at_.toNat! written && (written == path || written == "_root_." ++ path || written == "." ++ path) && (y == "" || stands text line.toNat! y) && Words.reason (parts name) (parts rest) (parts path) (parts space) (parts y)
    if !ok && no < 5 then IO.println s!"no reason: {l}"
    rows h texts f text (if ok then yes + 1 else yes) (if ok then no else no + 1)
  | _ => IO.println s!"not a row: {l}"; return (yes, no + 1)
def main : List String → IO UInt32
  | [table, reasons, texts] => do
    let b ← IO.FS.readBinFile table; let (t, size) := read b
    unless size == b.size do IO.println "file has the wrong size"; return 1
    let one := t.check
    let (yes, no) ← rows (← IO.FS.Handle.mk reasons .read) texts "" .empty 0 0
    IO.println s!"places {t.n}, rules {t.m}: held exactly by need: {if one then "YES" else "NO"}; written names that can mean what they hold: {yes}, not: {no}"
    return if one && no == 0 then 0 else 1
  | _ => return 2

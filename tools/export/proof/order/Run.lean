/- The two proved checks as a program. `full FILE`: what `export order` wrote. Exit 0 only for a yes. -/
import Raw
open Struct
def word (b : ByteArray) (i : Nat) : Nat :=
  ((b.get! (4*i)).toUInt32 ||| (b.get! (4*i+1)).toUInt32 <<< 8 ||| (b.get! (4*i+2)).toUInt32 <<< 16 ||| (b.get! (4*i+3)).toUInt32 <<< 24).toNat
def read (b : ByteArray) : Table × Nat :=
  let n := word b 0; let k := word b 1; let s := 2
  let o1 := s + n + 1; let o2 := o1 + k; let o3 := o2 + k; let o4 := o3 + n; let o5 := o4 + n; let o6 := o5 + n + 1; let o7 := o6 + n; let o8 := o7 + n
  ({ n, start := fun i => word b (s + i), tgt := fun i => word b (o1 + i), src := fun i => word b (o2 + i), stop := fun i => word b (o3 + i),
     weight := fun i => word b (o4 + i), sum := fun i => word b (o5 + i), up := fun i => word b (o6 + i), a := fun i => word b (o7 + i), b := fun i => word b (o8 + i) }, o8 + n)
def readRaw (b : ByteArray) (p n edges : Nat) : Raw × Nat :=
  let m := word b p; let k := word b (p + 1); let r := word b (p + 2); let o0 := p + 3; let o1 := o0 + k; let o2 := o1 + k; let o3 := o2 + k; let o4 := o3 + m; let o5 := o4 + r
  let o6 := o5 + r; let o7 := o6 + edges; let o8 := o7 + n; let o9 := o8 + m; let o10 := o9 + m; let o11 := o10 + m
  ({ m, k, r, src := fun i => word b (o0 + i), tgt := fun i => word b (o1 + i), hit := fun i => word b (o2 + i), place := fun i => word b (o3 + i), root := fun i => word b (o4 + i),
     rhit := fun i => word b (o5 + i), back := fun i => word b (o6 + i), head := fun i => word b (o7 + i), de := fun i => word b (o8 + i), df := fun i => word b (o9 + i),
     ue := fun i => word b (o10 + i), uf := fun i => word b (o11 + i) }, o11 + m)
def main : List String → IO UInt32
  | ["full", f] => do
    let b ← IO.FS.readBinFile f; let (t, q) := read b; let (g, e) := readRaw b q t.n (t.start t.n)
    unless 4 * e == b.size do IO.println "file has the wrong size"; return 1
    let one := t.check; let two := g.check t
    let live := (List.range g.m).foldl (fun s v => if g.at_ v < t.n then s else s + 1) 0
    IO.println s!"places {t.n}, edges {t.start t.n}, lines {t.sum t.n}: {if one then "YES" else "NO"}; real graph, nodes {g.m}, edges {g.k}: {if two && live == 0 then "YES" else "NO"}"
    return if one && two && live == 0 then 0 else 1
  | _ => return 2

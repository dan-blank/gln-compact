import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Defs

noncomputable section

namespace PadicSections
namespace G
namespace DigitBackgroundSet

open Finset KummerReductionSourceData

variable {K : Type} [Field K]

def backgroundLetters (q : ℕ) : Finset (Fin 3 → ℕ) :=
  (range q).biUnion fun d => {![d, 0, q - 1], ![d, q - 1, 0], ![d, q - 1, q - 1]}

abbrev FreeDigitWord (q i : ℕ) : Type := Fin i.factorial → ↥(backgroundLetters q)

def pv (n : ℕ) (arcs : List (ℕ × List (Fin 3 → ℕ))) (y : ℕ) : Option (Fin 3 → ℕ) :=
  (arcs.find? fun a => decide ((y % n + n - a.1 % n) % n < a.2.length)).map
    fun a => a.2.getD ((y % n + n - a.1 % n) % n) (fun _ => 0)

def arcsOf (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (n ta : ℕ) :
    List (ℕ × List (Fin 3 → ℕ)) :=
  (List.finRange X.J).map (fun j => (n - (X.la j n).val, wep.map (prj j))) ++ [(ta, blk)]

def dW (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (i ta : ℕ)
    (h : FreeDigitWord (qq X) i) : ℕ → Fin 3 → ℕ := fun y =>
  match pv i.factorial (arcsOf X wep blk i.factorial ta) y with
  | some l => l
  | none => (h ⟨y % i.factorial, Nat.mod_lt _ (Nat.factorial_pos i)⟩).1

open Classical in
def frac {q i : ℕ} (P : FreeDigitWord q i → Prop) : ℝ :=
  ((univ.filter P).card : ℝ) / (Fintype.card (FreeDigitWord q i) : ℝ)

def PositionsAdmissible (X : Src K) (L B n ta : ℕ) : Prop :=
  L ≤ n ∧ B ≤ n ∧ (∀ j, (ta + (X.la j n).val) % n + B ≤ n) ∧
  (∀ j, Disjoint (arc n 0 L) (arc n (ta + (X.la j n).val) B)) ∧
  (∀ j j', j ≠ j' → Disjoint (arc n (ta + (X.la j n).val) B) (arc n (ta + (X.la j' n).val) B)) ∧
  (∀ j j', j ≠ j' → Disjoint (arc n (n - (X.la j n).val) L) (arc n (n - (X.la j' n).val) L)) ∧
  (∀ j, Disjoint (arc n (n - (X.la j n).val) L) (arc n ta B)) ∧
  (∀ j j', j ≠ j' → ∀ j'', Disjoint (arc n (ta + (X.la j' n).val + n - (X.la j n).val) B)
    (arc n (n - (X.la j'' n).val) L)) ∧
  (∀ j j', j ≠ j' → Disjoint (arc n (ta + (X.la j' n).val + n - (X.la j n).val) B) (arc n ta B)) ∧
  (∀ j' j1 j2, j1 ≠ j' → j2 ≠ j' → j1 ≠ j2 →
    Disjoint (arc n (ta + (X.la j' n).val + n - (X.la j1 n).val) B)
      (arc n (ta + (X.la j' n).val + n - (X.la j2 n).val) B))

end DigitBackgroundSet
end G
end PadicSections

namespace PadicSections
namespace G
namespace DigitBackgroundSet

open Finset KummerReductionSourceData

variable {K : Type} [Field K]

def Pos : Prop :=
  ∀ (p : ℕ) (X : Src K), SrcAx p X → Far X → ∀ L B n₀ : ℕ, ∃ i0 : ℕ, ∀ i, i0 ≤ i →
    n₀ ≤ i.factorial ∧ ∃ ta : ℕ, PositionsAdmissible X L B i.factorial ta

def Rot : Prop :=
  ∀ (X : Src K), 2 ≤ qq X → ∀ (n : ℕ), 1 ≤ n → ∀ d : ℕ → Fin 3 → ℕ,
    (∀ x w, d x w < qq X) → (∀ x, d (x % n) = d x) → (∀ w, aOf X n d w ≠ 0) →
    (∀ w, (aOf X n d w).val = ∑ i ∈ range n, d i w * qq X ^ i) ∧
    ∀ j x, prj j (uL X n d x) = d ((x + n - (X.la j n).val) % n)

def dP {q i : ℕ} (P : Finset ℕ) (g : ℕ → Fin 3 → ℕ) (h : FreeDigitWord q i) : ℕ → Fin 3 → ℕ := fun y =>
  if y % i.factorial ∈ P then g (y % i.factorial)
  else (h ⟨y % i.factorial, Nat.mod_lt _ (Nat.factorial_pos i)⟩).1

end DigitBackgroundSet
end G
end PadicSections

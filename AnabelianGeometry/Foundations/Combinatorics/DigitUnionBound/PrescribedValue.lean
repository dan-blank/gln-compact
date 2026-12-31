import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace PrescribedValueMap

open Finset KummerReductionSourceData DigitBackgroundSet

variable {K : Type} [Field K]

def mt (n y : ℕ) (a : ℕ × List (Fin 3 → ℕ)) : Bool := decide ((y % n + n - a.1 % n) % n < a.2.length)

theorem prescribedValue_eq_map_find (n : ℕ) (arcs : List (ℕ × List (Fin 3 → ℕ))) (y : ℕ) :
    pv n arcs y = (arcs.find? (mt n y)).map
      fun a => a.2.getD ((y % n + n - a.1 % n) % n) (fun _ => 0) := rfl

theorem prescribedValue_lt (n q : ℕ) (hq : 0 < q) (arcs : List (ℕ × List (Fin 3 → ℕ)))
    (hA : ∀ a ∈ arcs, ∀ l ∈ a.2, ∀ w, l w < q) (y : ℕ) (l : Fin 3 → ℕ)
    (h : pv n arcs y = some l) : ∀ w, l w < q := by
  rw [prescribedValue_eq_map_find, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  have ham := List.mem_of_find?_eq_some ha
  intro w
  rw [List.getD_eq_getElem?_getD]
  cases hg : a.2[(y % n + n - a.1 % n) % n]? with
  | none => simpa using hq
  | some l' => simpa using hA a ham l' (List.mem_of_getElem? hg) w

end PrescribedValueMap
end G
end PadicSections

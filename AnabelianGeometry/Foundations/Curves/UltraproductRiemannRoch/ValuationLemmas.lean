import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

section Pl
universe u
variable {K F : Type u} [Field K] [Field F] [Algebra K F]

def poleBoundSubmodule (D : B.HDiv K F) : Submodule K F where
  carrier := {f | B.InL D f}
  zero_mem' := fun V t _ => by simp
  add_mem' := fun {a b} ha hb V t ht =>
    le_trans (V.1.valuation.map_add a b) (max_le (ha V t ht) (hb V t ht))
  smul_mem' := fun c a ha V t ht => by
    simp only [Algebra.smul_def, map_mul]
    have hc : V.1.valuation (algebraMap K F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    exact (mul_le_of_le_one_left' hc).trans (ha V t ht)

theorem mem_riemannRochSpace_iff₄ (D : B.HDiv K F) (f : F) : f ∈ B.LSp D ↔ B.InL D f := by
  have : B.LSp D = poleBoundSubmodule D := Submodule.span_eq (poleBoundSubmodule D)
  rw [this]; rfl

end Pl

end G
end PadicSections

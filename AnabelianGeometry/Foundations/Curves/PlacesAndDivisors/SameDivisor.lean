import Mathlib
import AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.ValuationLemmas
import AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.DivisorsAndWeilDifferentials

noncomputable section

namespace PadicSections
namespace G
namespace FunctionsWithSameDivisor

open PadicSections.B PadicSections.G.PrincipalDivisorValuation

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem mem_riemannRochSpace_iff₃ {D : HDiv ka K} {f : K} : f ∈ LSp D ↔ InL D f := by
  constructor
  · intro hf
    refine Submodule.span_induction (p := fun x _ => InL D x) (fun x hx => hx) ?_ ?_ ?_ hf
    · intro V t _; simp
    · intro x y _ _ hx hy V t ht
      exact (V.1.valuation.map_add _ _).trans (max_le (hx V t ht) (hy V t ht))
    · intro c x _ hx V t ht
      rw [Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans (hx V t ht)
  · intro h; exact Submodule.subset_span h

end FunctionsWithSameDivisor
end G
end PadicSections

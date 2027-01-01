import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G
namespace DivisorDegreeElementary

open B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem inRiemannRoch_of_mem {D : HDiv K F} {f : F} (h : f ∈ LSp D) : InL D f := by
  let M : Submodule K F :=
    { carrier := {f | InL D f}
      zero_mem' := by
        show InL D 0
        intro V t _
        simp
      add_mem' := by
        intro a b ha hb
        show InL D (a + b)
        intro V t ht
        exact (V.1.valuation.map_add a b).trans (max_le (ha V t ht) (hb V t ht))
      smul_mem' := by
        intro c a ha
        show InL D (c • a)
        intro V t ht
        rw [Algebra.smul_def, map_mul]
        have hc : V.1.valuation (algebraMap K F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
        exact (mul_le_of_le_one_left' hc).trans (ha V t ht) }
  have hle : LSp D ≤ M := Submodule.span_le.2 (fun x hx => hx)
  exact hle h

end DivisorDegreeElementary
end G
end PadicSections

import Mathlib
import AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def JsU : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ X : C.Dv, X ∈ B.DegreeZeroDivisors Ω C.F →
    ∃ y₁ ∈ B.Prin Ω C.F, ∃ (E : C.Dv) (r : ℕ), 0 ≤ E ∧ E.deg = r ∧ r ≤ C.g ∧
      X + y₁ = E - C.nInf r ∧ C.RiemannRochProductSpace X = B.LSp (C.nInf (3 * (C.g : ℤ)) - E)

end PadicSections.G.ThetaVarieties

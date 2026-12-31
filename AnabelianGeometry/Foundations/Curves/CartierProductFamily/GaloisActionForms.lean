import Mathlib
import AnabelianGeometry.Foundations.Curves.CartierProductFamily.MultipliedFamily
import AnabelianGeometry.Foundations.Curves.CartierStableForms.ConjugateDivisors

noncomputable section

open Classical

namespace PadicSections.G.GaloisActionBiforms

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem lift_semi {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (ω : Ω) (x : C.F) :
    (C.lift σ).σ (ω • x) = σ ω • (C.lift σ).σ x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, (hC.2.2.2.2.2.2.1 σ).1]

end PadicSections.G.GaloisActionBiforms

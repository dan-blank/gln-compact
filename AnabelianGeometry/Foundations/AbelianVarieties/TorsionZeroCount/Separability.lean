import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part07

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace PointFieldSeparableMultiple

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p h : ℕ}

theorem agree (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) {x : T.M} (σ σ' : Ω ≃ₐ[K] Ω)
    (hs : σ • x - σ' • x ∈ T.Λ) : ∀ a ∈ T.fl x, σ a = σ' a := by
  intro a ha
  have h1 : (σ'⁻¹ * σ) • x - x ∈ T.Λ := by
    have := (hT.o4 σ'⁻¹).1 _ hs
    rw [smul_sub, ← mul_smul, ← mul_smul, inv_mul_cancel, one_smul] at this
    exact this
  have h2 := hT.o5f x (σ'⁻¹ * σ) h1 a ha
  have h3 : σ' ((σ'⁻¹ * σ) a) = σ' a := by rw [h2]
  rw [AlgEquiv.mul_apply] at h3
  simpa using h3

end PointFieldSeparableMultiple

end PadicSections.G.Mv

import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.InducedJacobianMap

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section G

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem inv_mem_rationalAutomorphisms {C : Cv K Ω} {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) : γ⁻¹ ∈ RationalAutomorphisms k C := by
  intro f
  have h := hγ (γ⁻¹ f)
  have e : γ (γ⁻¹ f) = f := by simp [AlgEquiv.aut_inv]
  rw [e] at h
  exact h.symm

end G

end PadicSections.G.Mv

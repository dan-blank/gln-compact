import Mathlib
import AnabelianGeometry.Foundations.Curves.FrobeniusTwists.FiniteExtension
import AnabelianGeometry.Foundations.FundamentalGroups.Specialization.FunctionFieldFinite
import AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.Separability

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace AlgebraicOfIntegral

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem alg_of_mem (E₁ : IntermediateField k Ω) (hE₁ : B.IsFunField k E₁) {τ : Ω} (hτE₁ : τ ∈ E₁)
    (hτ : Transcendental k τ) {c : Ω} (hc : c ∈ E₁) : IsAlgebraic (adjoin k {τ}) c := by
  let z : E₁ := ⟨τ, hτE₁⟩
  have hz : Transcendental k z := by
    have : Transcendental k (algebraMap E₁ Ω z) := hτ
    exact (transcendental_algebraMap_iff (algebraMap E₁ Ω).injective).1 this
  have halg := (PadicSections.G.HR.of_transc hE₁ hz).1
  let f : E₁ →ₐ[k] Ω := E₁.val
  have hmap : (adjoin k {z}).map f = adjoin k {τ} := by
    rw [adjoin_map, Set.image_singleton]; rfl
  let e : adjoin k {z} ≃+* adjoin k {τ} :=
    ((adjoin k {z}).equivMap f).toRingEquiv.trans (IntermediateField.equivOfEq hmap).toRingEquiv
  have he : (algebraMap (adjoin k {τ}) Ω).comp (e : _ →+* _) =
      (f : E₁ →+* Ω).comp (algebraMap (adjoin k {z}) E₁) := by
    ext a; rfl
  have := IsAlgebraic.ringHom_of_comp_eq e (f : E₁ →+* Ω) (halg.isAlgebraic ⟨c, hc⟩) e.injective he
  exact this

end AlgebraicOfIntegral

end PadicSections.G.Mv

import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.InducedJacobianMap.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section B

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem vl_push_apply {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) (g : C.F) :
    C.vl (B.HPlace.push (ka γ) V) (γ g) = C.vl V g := by
  have e : (fun a : Ω => (B.HPlace.push (ka γ) V).1.valuation (γ g - algebraMap Ω C.F a) < 1) =
      (fun a : Ω => V.1.valuation (g - algebraMap Ω C.F a) < 1) := by
    funext a
    apply propext
    have h := B.HPlace.push_lt_iff (ka γ) V (γ g - algebraMap Ω C.F a) 1
    refine Iff.trans ?_ (h.trans ?_)
    · rw [map_one]
    · change V.1.valuation (γ.symm (γ g - algebraMap Ω C.F a)) < V.1.valuation (γ.symm 1) ↔ _
      rw [map_sub, AlgEquiv.symm_apply_apply, AlgEquiv.commutes, map_one, map_one]
  simp only [Cv.vl, e]

theorem rp_place_push_comm (hJ8 : J8) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (h0 : C.IsCurveModel)
    {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) {s : Sp Ω} {u : ValuationSubring C.F} {rd : u →+* C.F}
    {rp : C.CurvePlace₂ → C.CurvePlace₂} (hs : s.IsSpecializationOver (k0 K k Ω)) (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) (x : C.CurvePlace₂) :
    rp (B.HPlace.push (ka γ) x) = B.HPlace.push (ka γ) (rp x) := by
  have H := (hJ8 p K k Ω hp hU C h0 s u rd rp hs hR).1
  have hγ' := inv_mem_rationalAutomorphisms hγ
  apply (H _ _).2
  intro f hf hfW
  have hg : γ.symm f ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
    have := (hγ' f).1 hf
    simpa [AlgEquiv.aut_inv] using this
  have hgW : γ.symm f ∈ (rp x).1 := by
    change (ka γ).σ.symm f ∈ (rp x).1 at hfW
    exact hfW
  obtain ⟨h1, h2⟩ := (H x (rp x)).1 rfl (γ.symm f) hg hgW
  have ef : f = γ (γ.symm f) := (AlgEquiv.apply_symm_apply γ f).symm
  refine ⟨?_, ?_⟩
  · change (ka γ).σ.symm f ∈ x.1
    exact h1
  · rw [ef, vl_push_apply, vl_push_apply]
    exact h2

end B

end PadicSections.G.Mv

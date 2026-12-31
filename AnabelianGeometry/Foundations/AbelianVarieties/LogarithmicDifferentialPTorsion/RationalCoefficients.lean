import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.DerivativePoleBound

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ProjectionCoefficientMembership

theorem proj {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) :
    ∃ π : Ω →ₗ[L] L, π 1 = 1 := by
  have h1 : (1 : Ω) ∉ (⊥ : Submodule L Ω) := by simp
  obtain ⟨g, -, hg⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule L Ω) →ₗ[L] L) h1 1
  exact ⟨g, hg⟩

theorem uniq (hLD : PlaceDivisorFirstStatement) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) (L : IntermediateField K Ω) (π : Ω →ₗ[L] L) {n n' : ℕ} (a : Fin n → Ω) (x : Fin n → C.F)
    (a' : Fin n' → Ω) (x' : Fin n' → C.F) (hx : ∀ i, x i ∈ C.FunctionSubfieldOver L) (hx' : ∀ i, x' i ∈ C.FunctionSubfieldOver L)
    (he : ∑ i, a i • x i = ∑ i, a' i • x' i) :
    ∑ i, ((π (a i) : L) : Ω) • x i = ∑ i, ((π (a' i) : L) : Ω) • x' i := by
  have h0 : ∑ i, (Fin.append a (-a')) i • (Fin.append x x') i = 0 := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    rw [he, add_neg_cancel]
  have hxa : ∀ i, (Fin.append x x') i ∈ C.FunctionSubfieldOver L := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hx j
    · simpa using hx' j
  have h1 := hLD p K k Ω hp hU C hC L π _ _ _ hxa h0
  rw [Fin.sum_univ_add] at h1
  simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, map_neg, IntermediateField.coe_neg,
    neg_smul, Finset.sum_neg_distrib] at h1
  exact eq_of_add_neg_eq_zero h1 |>.trans rfl

end ProjectionCoefficientMembership

end PadicSections.G.Mv

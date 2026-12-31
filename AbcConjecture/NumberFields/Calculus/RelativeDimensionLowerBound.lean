import AbcConjecture.NumberFields.Calculus.Defs
import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations
import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

theorem relativeDim_ge_of_eval_ne_zero {b : Submodule K (TruncatedDistribution p dep K N)} {F : O K dep} {z : Pt p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ weightedDegreeLT p dep K 1 θ, F * Q ∈ annihilatedPolynomials p dep K N b) :
    (Module.finrank K (weightedDegreeLT p dep K 1 θ) : ℝ) ≤ relativeFinrank (ann p dep K N (indGt dep K z (towerIndicator Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : towerIndicator (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [towerIndicator]
  have := finrank_le_rel (a := ann p dep K N (indGt dep K z (towerIndicator Finset.univ) θ)) (b := b)
    (M := (weightedDegreeLT p dep K 1 θ).map (LinearMap.mulLeft K F)) (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [perp_ann_eq_inf, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : tr dep K z Q ∈ weightedDegreeGT p dep K 1 θ := indGt_of_mul hF h2
      have h4 := tr_dLt (fun _ => zero_le_one) z hQ
      have h5 : tr dep K z Q = 0 := by
        by_contra h6
        obtain ⟨a, ha⟩ := support_nonempty.2 h6
        exact lt_asymm (mem_dGt.1 h3 a ha) (mem_dLt.1 h4 a ha)
      have h7 := tr_add (-z) z Q
      rw [h5, map_zero, neg_add_cancel, tr_zero] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [relativeFinrank, le_sub_iff_add_le]
  exact_mod_cast this
end

end AbcNumberFields.BlockC

import AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open MvPolynomial

namespace MumfordTateTateForms
variable {K : IntermediateField ℚ ℂ} {A : Type} {B B' H : ℝ} {R R' : MvPolynomial A K} {n : ℕ}

noncomputable def l1 (σ : ℂ ≃+* ℂ) (R : MvPolynomial A K) : ℝ := ∑ μ ∈ R.support, ‖σ (R.coeff μ : ℂ)‖
def PSm (B : ℝ) (R : MvPolynomial A K) : Prop := (∀ μ, IsIntegral ℤ (R.coeff μ : ℂ)) ∧ ∀ σ, l1 σ R ≤ B

theorem subfield_coe_complex_add (x y : K) : ((x + y : K) : ℂ) = x + y := rfl
theorem subfield_coe_complex_zero : ((0 : K) : ℂ) = 0 := rfl
theorem coeff_l1_eq_sum_of_support_subset (σ : ℂ ≃+* ℂ) (R : MvPolynomial A K) {s : Finset (A →₀ ℕ)} (hs : R.support ⊆ s) :
    l1 σ R = ∑ μ ∈ s, ‖σ (R.coeff μ : ℂ)‖ :=
  Finset.sum_subset hs fun μ _ hμ => by rw [notMem_support_iff.1 hμ, subfield_coe_complex_zero, map_zero, norm_zero]

theorem coeff_l1_add_le (σ : ℂ ≃+* ℂ) (R R' : MvPolynomial A K) : l1 σ (R + R') ≤ l1 σ R + l1 σ R' := by
  classical
  rw [coeff_l1_eq_sum_of_support_subset σ (R + R') support_add, coeff_l1_eq_sum_of_support_subset σ R Finset.subset_union_left,
    coeff_l1_eq_sum_of_support_subset σ R' Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [MvPolynomial.coeff_add, subfield_coe_complex_add, map_add]
  exact norm_add_le _ _

theorem isIntegral_coeff_add_complex (h : ∀ μ, IsIntegral ℤ (R.coeff μ : ℂ)) (k : ∀ μ, IsIntegral ℤ (R'.coeff μ : ℂ)) :
    ∀ μ, IsIntegral ℤ ((R + R').coeff μ : ℂ) := fun μ => by
  rw [MvPolynomial.coeff_add, subfield_coe_complex_add]; exact (h μ).add (k μ)

theorem PSm.mono (h : PSm B R) (l : B ≤ B') : PSm B' R := ⟨h.1, fun σ => (h.2 σ).trans l⟩

theorem PSm.add (h : PSm B R) (k : PSm B' R') : PSm (B + B') (R + R') :=
  ⟨isIntegral_coeff_add_complex h.1 k.1, fun σ => (coeff_l1_add_le σ R R').trans (add_le_add (h.2 σ) (k.2 σ))⟩

end MumfordTateTateForms

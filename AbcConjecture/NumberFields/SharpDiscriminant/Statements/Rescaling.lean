module
public import AbcConjecture.NumberFields.Foundations.LiouvilleRule
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Core
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

theorem null_le_null_div (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ) {k k' : ℕ} (hk : k ≤ k')
    {c : ℝ} (hc : 0 < c) (r : Pt p κ (O K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → O K fun _ : ι => n)
    (j : ℕ) : null p K n k r τ γ U j ≤ null p K n k' r (fun l => τ l / c) (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, weightedDegreeLE p (fun _ : ν => n) K 1 k ≤ weightedDegreeLE p (fun _ : ν => n) K 1 k' := by
    intro ν Q h
    exact mem_dLe.2 fun a ha => (mem_dLe.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ, weightedDegreeLE p (fun _ : ι => n) K τ x ≤ weightedDegreeLE p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine mem_dLe.2 fun a ha => ?_
    have e : deg p (fun l => τ l / c) a = deg p τ a / c := by
      simp only [deg, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (mem_dLe.1 h a ha) hc.le
  have rel : null₀ p K n k r ≤ null₀ p K n k' r := Submodule.map_mono (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left rel _) ih) one))

end AbcNumberFields.SharpDiscriminant.Core

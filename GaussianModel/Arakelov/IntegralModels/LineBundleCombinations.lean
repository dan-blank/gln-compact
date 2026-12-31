import GaussianModel.Arakelov.IntegralModels.MultihomogeneousForms

noncomputable section
namespace Arakelov.Statement
open MvPolynomial Finset
variable {ι : Type} [Fintype ι] {r : ℕ} {P : MvPolynomial ι ℝ}

theorem exists_moments {N : Type} {φ : N → ℝ} {s : ι → Set N} (h : ∀ i, (φ '' s i).Infinite) (n : ℕ) (t : (ι →₀ ℕ) → ℝ) :
    ∃ c : (ι → N) →₀ ℝ, (∀ a ∈ c.support, ∀ i, a i ∈ s i) ∧ ∀ m : ι →₀ ℕ, m.degree ≤ n → (c.sum fun a x => x * ∏ i, φ (a i) ^ m i) = t m := by
  classical
  let D := {m : ι →₀ ℕ | m.degree ≤ n}
  have : Fintype D := (Finsupp.finite_of_degree_le n).fintype
  have : Submodule.span ℝ ((fun a (m : D) => ∏ i, φ (a i) ^ m.1 i) '' {a : ι → N | ∀ i, a i ∈ s i}) = ⊤ := by
    refine Submodule.dualAnnihilator_eq_bot_iff.1 (bot_unique fun ℓ k => (Pi.basisFun ℝ D).ext fun m => ?_)
    have := funext_set (p := ∑ m : D, monomial m.1 (ℓ (Pi.single m 1))) (q := 0) _ h fun x p => by
      choose a p e using fun i => p i trivial
      have := (Submodule.mem_dualAnnihilator _).1 k _ (Submodule.subset_span ⟨a, p, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ] at this
      simpa [eval_monomial, ← e, mul_comm, ← Pi.single_apply, Pi.single_comm] using this
    simpa [coeff_sum, Subtype.val_inj] using congr(($this).coeff m)
  obtain ⟨c, l, e⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 (this.ge (x := (t ·)) trivial)
  exact ⟨c, l, fun m k => by simpa [Finsupp.linearCombination_apply, Finsupp.sum] using congrFun e ⟨m, k⟩⟩

end Arakelov.Statement

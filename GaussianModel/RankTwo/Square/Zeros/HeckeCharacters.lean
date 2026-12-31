import GaussianModel.Foundations.Hecke.LaplaceTransforms
import GaussianModel.Foundations.Hecke.LFunctions.Growth
import GaussianModel.Foundations.ArtinReciprocity.RayClassGroups

noncomputable section
namespace RankTwoForms.FewZeros
open GaussianFoundations GaussianFoundations.Statement Hecke NumberField Filter Complex Ideal
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

theorem exists_monomial {ι : Type} [Fintype ι] (ψ : ι → Hecke K) (k : ι → ℤ) : ∃ φ : Hecke K, ∏ i, (ψ i).𝔪 ≤ φ.𝔪 ∧ φ.t = ∑ i, k i • (ψ i).t ∧
    φ.n = ∑ i, k i • (ψ i).n ∧ ∀ 𝔞 ≠ ⊥, (∀ i, IsCoprime 𝔞 (ψ i).𝔪) → φ.χ 𝔞 = ∏ i, (ψ i).χ 𝔞 ^ k i := by
  classical
  have m : k ∈ AddSubgroup.closure (.range (Pi.basisFun ℤ ι)) := by rw [← Submodule.span_int_eq_addSubgroupClosure]; simp
  induction m using AddSubgroup.closure_induction with
  | mem _ m => obtain ⟨i, rfl⟩ := m; exact ⟨ψ i, prod_le_inf.trans (Finset.inf_le (by simp)), by simp [Pi.single_apply]⟩
  | zero => exact ⟨1, by simp +contextual [one_χ]⟩
  | add k l _ _ a b =>
    obtain ⟨φ, m, t, n, e⟩ := a; obtain ⟨φ', m', t', n', e'⟩ := b
    refine ⟨φ * φ', le_inf m m', ?_, ?_, fun 𝔞 z c => by simp [e 𝔞 z c, e' 𝔞 z c, zpow_add₀ ((ne_zero_iff _).2 ⟨z, c _⟩), Finset.prod_mul_distrib]⟩ <;>
      simp only [mul_t, mul_n, t, t', n, n', Pi.add_apply, add_smul, Finset.sum_add_distrib]
  | neg k _ a =>
    obtain ⟨φ, m, t, n, e⟩ := a
    exact ⟨φ⁻¹, m, by simp [t], by simp [n], fun 𝔞 z c => by simp [e 𝔞 z c, ← inv_eq_conj (Hecke.norm_eq _ 𝔞 z (c _))]⟩

theorem exists_products {ι : Type} [Fintype ι] (ψ : ι → Hecke K) : ∃ C ≥ 0, ∀ k : ι → ℤ, ∃ φ : Hecke K,
    (∀ 𝔞 ≠ ⊥, (∀ i, IsCoprime 𝔞 (ψ i).𝔪) → φ.χ 𝔞 = ∏ i, (ψ i).χ 𝔞 ^ k i) ∧
    ∀ X ≥ (1 : ℝ), (∀ i, |(k i : ℝ)| ≤ X) → ∀ s, ‖s‖ ≤ X → φ.logCond s ≤ C * (1 + Real.log X) := by
  let ω := power 0 (∏ i, (ψ i).𝔪) (Finset.prod_ne_zero_iff.2 fun i _ => (ψ i).ne_bot)
  obtain ⟨A, a, e⟩ : ∃ A > 0, A = 3 + ∑ i, ‖(ψ i).n‖ + ∑ i, ‖(ψ i).t‖ := ⟨_, by positivity, rfl⟩
  refine ⟨Real.log ω.level + Module.finrank ℚ K * (A + 1), by positivity, fun k => (exists_monomial ψ k).imp fun φ ⟨m, t, n, h⟩ => ⟨h, fun X x l s u => ?_⟩⟩
  have b {M : Type} [NormedAddCommGroup M] (f : ι → InfinitePlace K → M) v : ‖(∑ i, k i • f i) v‖ ≤ X * ∑ i, ‖f i‖ := (norm_le_pi_norm ..).trans <| by
    rw [Finset.mul_sum]; exact norm_sum_le_of_le _ fun i _ => (norm_zsmul_le ..).trans (mul_le_mul_of_nonneg_right (l i) (norm_nonneg _))
  have o := Real.log_nonneg x
  rw [add_mul, mul_assoc, ← sum_mult, Finset.sum_mul, logCond]
  gcongr ?_ + ∑ v, _ * ?_ with v
  · refine le_trans (Real.log_le_log (mod_cast φ.level_pos) (Nat.cast_le.2 ?_)) (le_mul_of_one_le_right (by positivity) (by simpa))
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd ω.absNorm_pos (absNorm_dvd_absNorm_of_le m))
  have c : ‖φ.shift v‖ ≤ ‖φ.n v‖ + ‖φ.t v‖ := by
    rw [shift, norm_div]
    refine (div_le_self (norm_nonneg _) (by simpa using InfinitePlace.one_le_mult)).trans (norm_sub_le_of_le ?_ (by simp))
    rw [Complex.norm_natCast, Int.norm_eq_abs]; norm_cast; rw [Hecke.order]; grind
  have : 2 + ‖s + φ.shift v‖ ≤ A * X := by rw [t, n] at c; rw [e]; linarith [norm_add_le s (φ.shift v), b (fun i => (ψ i).t) v, b (fun i => (ψ i).n) v]
  grw [this, Real.log_mul a.ne' (by positivity), Real.log_le_self a.le]; nlinarith

end RankTwoForms.FewZeros

import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section12.Lemmas
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part28
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part43

noncomputable section
namespace ProPGrothendieck.CurveTowers.V.L
open ProPGrothendieck.CurveTowers.T.L hiding IsCircleCoordinate ForAllCyclicTowersWithFamily GenusOneLevelParameterLemma D5 D8 GenusOneCoreLemma C2
open Filter IntermediateField ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial Topology
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition co_m norm_pow_sub_le_inv_and_valuation_pow co_M co_ap dvd_appr_one_of_dvd characterValueIs exists_teichmuller_norm_sub_pow_lt_one)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime]
variable {K₁ K : IntermediateField ℚ_[p] (Qb p)} {E b m d i k M A e r : ℕ} {ϖ β a ω : Qb p} {S Ψ B Ψ₁ B₁ : (Qb p)[X]} {R R₁ : Set (Qb p)} {γ : ℝ} {Z : Subgroup (Qb p ≃ₐ[K] Qb p)}
theorem aq_of_norm_coeff_sub_ty_lt_one (ba : Ba K E ϖ) {t s : ℕ → Qb p} {t₀ c : Qb p} {κ : ℕ} {l : ℝ} (o : PadicElementCondition ω) (o0 : ω ≠ 0) (h0 : PadicElementCondition t₀) (c1 : ‖c‖ = 1) (h1 : ‖c - t₀ ^ p ^ r‖ < 1)
    (h : ∀ m, B.coeff m ∈ K ∧ PadicElementCondition (t m) ∧ ValuationAtLeast₂ (ϖ ^ M * B.coeff m - t m) (1 / E) ∧ (m * l ≤ 1 → ‖t m ^ p ^ r - c * s m‖ < 1)) (g : ∀ m : ℕ, ‖(m + 1) * s (m + 1) - PowerCoeff (ω ^ p ^ r) κ m‖ < 1) :
    DerivativeHasPowerLead K ϖ ω t₀ B M κ l (1 / E) := fun m => by
  have E0 : (0 : ℝ) < 1 / E := by have := Nat.pos_of_ne_zero ba.2.1; positivity
  refine ⟨(h m).1, by simpa using r2_add ((h m).2.2.1.trans (c2_r1.2 E0).le) (c2_t1 (h m).2.1), fun u => vg_inv_of_ba_of_norm_lt_one ba ?_ ?_⟩
  · rw [coeff_derivative, powerCoeff_eq_choose_mul_pow]
    exact sub_mem (mul_mem (pow_mem ba.2.2.2.1 _) (mul_mem (h _).1 (add_mem (_root_.natCast_mem _ _) (one_mem _)))) (mul_mem (ba.2.2.1 _ h0) (mul_mem (_root_.intCast_mem _ _) (pow_mem (ba.2.2.1 _ o) _)))
  obtain ⟨-, a1, a2, a3⟩ := h (m + 1)
  have g := g m
  rw [powerCoeff_eq_choose_mul_pow] at g ⊢
  generalize (κ.choose m : ℤ) = z at g ⊢
  have n1 := fun z : ℤ => IsUltrametricDist.norm_intCast_le_one (Qb p) z
  have n2 : ‖ω ^ (κ - m)‖ ≤ 1 := by simp [norm_eq_one_of_ne_zero_of_teichmuller o o0]
  have n3 : ∀ {a : Qb p}, ‖a‖ ≤ 1 → ‖a ^ p ^ r‖ ≤ 1 := fun h => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
  rw [pow_right_comm] at g
  generalize ω ^ (κ - m) = y at g n2 ⊢
  have f := norm_sub_lt_one_of_pow_prime_pow_sub r (r2_mul (n1 (m + 1)) (c2_t1 a1)) (r2_mul (c2_t1 h0) (r2_mul (n1 z) n2)) ((norm_sub_lt_of_lt_of_lt₂ (norm_add_lt_of_lt_of_lt (norm_add_lt_of_lt_of_lt (norm_add_lt_of_lt_of_lt (norm_mul_lt_one_of_le_one_of_lt_one (n3 (c2_t1 a1)) (norm_intCast_pow_prime_pow_sub_lt_one (m + 1) r))
    (norm_mul_lt_one_of_le_one_of_lt_one (n1 (m + 1)) (a3 (by simpa using u)))) (norm_mul_lt_one_of_le_one_of_lt_one c1.le g)) (norm_mul_lt_one_of_le_one_of_lt_one (r2_mul (n1 z) (n3 n2)) h1)) (norm_mul_lt_one_of_le_one_of_lt_one (r2_mul (n3 (c2_t1 h0)) (n3 n2)) (norm_intCast_pow_prime_pow_sub_lt_one z r))).trans_eq' (congrArg _ (by
      simp only [mul_pow]; push_cast; ring)))
  exact (norm_add_lt_of_lt_of_lt (norm_mul_lt_one_of_le_one_of_lt_one (n1 (m + 1)) (a2.trans_lt (c2_r1.2 E0))) f).trans_eq' (congrArg _ (by rw [coeff_derivative]; push_cast; ring))
end
end ProPGrothendieck.CurveTowers.V.L

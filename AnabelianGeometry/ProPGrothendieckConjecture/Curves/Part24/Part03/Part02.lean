import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section12.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.X.L
open ProPGrothendieck.CurveTowers.V.L hiding HasLinearLead TwoTowerAuxiliaryStatement C2 HyperellipticCircleData Q0 Q1 D1 ForAllTwoTowerFamilies HyperellipticLevelParameterLemma D5 D8 HyperellipticCoreLemma
open ProPGrothendieck.CurveTowers.T.L hiding IsCircleCoordinate ForAllCyclicTowersWithFamily GenusOneLevelParameterLemma D5 D8 GenusOneCoreLemma C2
open Filter IntermediateField ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial Topology
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition co_m norm_pow_sub_le_inv_and_valuation_pow co_M co_ap dvd_appr_one_of_dvd characterValueIs exists_teichmuller_norm_sub_pow_lt_one)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime]
theorem Ve_pow_div_mul_pow {x y z : Qb p} {m₀ r₀ e j h b J N L A I 𝓃 : ℕ} (l : j < h) (l' : h < b) (e0 : e ≠ 0) (n : N + L * p ^ (h - j) = m₀ * J) (a : A = m₀ * I + 𝓃 * r₀) (hy : HasValuationEq y (L / e))
    (hx : HasValuationEq (x ^ p ^ 0) ((p ^ 0 * m₀ : ℕ) / (e * p ^ (b - j) : ℕ))) (hz : HasValuationEq (z ^ p ^ 0) ((p ^ 0 * r₀ : ℕ) / (e * p ^ (b - j) : ℕ))) :
    HasValuationEq (x ^ (J * p ^ (b - h) + I) / y * z ^ 𝓃) ((N * p ^ (b - h) + A : ℕ) / (e * p ^ (b - j) : ℕ)) := by
  rw [pow_zero, pow_one, one_mul] at hx hz
  convert valuation_eq_mul_add (ve_div_of_ve (ve_pow_of_ve hx _) hy) (ve_pow_of_ve hz 𝓃) using 1
  have := hp.out.ne_zero
  push_cast
  rw [show b - j = h - j + (b - h) by omega, pow_add, show (N : ℝ) = m₀ * J - L * p ^ (h - j) by rw [eq_sub_iff_add_eq]; exact_mod_cast n, show (A : ℝ) = m₀ * I + 𝓃 * r₀ by exact_mod_cast a]
  field_simp
  ring
variable {K₁ K : IntermediateField ℚ_[p] (Qb p)} {E b m d i k M A e r : ℕ} {ϖ β a ω : Qb p} {S Ψ B Ψ₁ B₁ : (Qb p)[X]} {R R₁ : Set (Qb p)} {γ : ℝ} {Z : Subgroup (Qb p ≃ₐ[K] Qb p)}
theorem norm_coeff_zero_one_eq_one_of_hasPowerLead {𝓃 : ℕ} (pn : ¬ p ∣ 𝓃) {l : ℝ} (mq : HasPowerLead K ϖ β ω Ψ 𝓃 A i l γ) (l1 : l ≤ 1) (γ0 : 0 < γ) : ‖Ψ.coeff 0‖ = 1 ∧ ‖Ψ.coeff 1‖ = 1 := by
  obtain ⟨a1, a2, ⟨c, c0, c1, h⟩, -⟩ := mq
  have k : ∀ m : ℕ, m * l ≤ 1 → ‖PowerCoeff ω 𝓃 m‖ = 1 → ‖Ψ.coeff m‖ = 1 := fun m u v => by
    have e : ‖c * PowerCoeff ω 𝓃 m‖ = 1 := by rw [norm_mul, v, norm_eq_one_of_ne_zero_of_teichmuller c1 c0, one_mul]
    rw [← e, ← r1_add (((h m u).trans_lt (c2_r1.2 γ0)).trans_eq e.symm), add_sub_cancel]
  exact ⟨k 0 (by simp) (by simp [powerCoeff_eq_choose_mul_pow, norm_eq_one_of_ne_zero_of_teichmuller a1 a2]), k 1 (by simpa) (by simpa [powerCoeff_eq_choose_mul_pow, norm_eq_one_of_ne_zero_of_teichmuller a1 a2] using AbsoluteGenusZero.padicAlgCl_norm_natCast_eq_one pn)⟩
end
end ProPGrothendieck.CurveTowers.X.L

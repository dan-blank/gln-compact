import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.OneLevel
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.KummerExponents

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace PadicInt Topology
variable {p r : ℕ} [Fact p.Prime] [Fact r.Prime] {ζ : ℕ → Qb p} {σ : padicAbsGaloisGroup p} {x y : ℂ_[p]} {a b : ℤ_[r]}
theorem k1_p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem k1_nz (a : ℤ_[p]) : ‖zC p a‖ = ‖a‖ := padicComplex_norm_algebraMap _
theorem k1_sz (σ : padicAbsGaloisGroup p) (a : ℤ_[p]) : σ • zC p a = zC p a := padicAbsGalois_smul_algebraMap σ _
theorem k1_div (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a / b) = σ • a / σ • b := map_div₀ (galoisExtendCompletion σ) a b
theorem k1_fz (z : IsCompatibleRootsOfUnity₃ r ζ) (h : HasKummerExponent ζ σ x a) (m : ℕ) : σ (ζ m) = ζ m := (algebraMap (Qb p) ℂ_[p]).injective ((padicAbsGalois_smul_coe σ _).symm.trans ((smul_eq_self_of_Ka z h).2 m))
variable (hp : p ≠ 2) (z : IsCompatibleRootsOfUnity₃ r ζ)
include hp z
theorem k1_ex (f : ∀ m, σ (ζ m) = ζ m) (n : x ≠ 0) (e : σ • x = x) : ∃ a : ℤ_[r], HasKummerExponent ζ σ x a := (((kummerExponentsExist_holds p hp r).2 ζ z σ x).1 f n e).exists
theorem hasKummerExponent_unique (h : HasKummerExponent ζ σ x a) (k : HasKummerExponent ζ σ x b) : a = b := (((kummerExponentsExist_holds p hp r).2 ζ z σ x).1 (k1_fz z h) h.1 (smul_eq_self_of_Ka z h).1).unique h k
theorem k1_mul (h : HasKummerExponent ζ σ x a) (k : HasKummerExponent ζ σ y b) : HasKummerExponent ζ σ (x * y) (a + b) := (((kummerExponentsExist_holds p hp r).2 ζ z σ x).2 a b h).1 y k
theorem k1_q (h : HasKummerExponent ζ σ x a) (k : HasKummerExponent ζ σ y b) : HasKummerExponent ζ σ (x / y) (a - b) := by
  obtain ⟨c, e⟩ := k1_ex hp z (k1_fz z h) (div_ne_zero h.1 k.1) (by rw [k1_div, (smul_eq_self_of_Ka z h).1, (smul_eq_self_of_Ka z k).1])
  have := k1_mul hp z e k
  rw [div_mul_cancel₀ _ k.1] at this
  rwa [hasKummerExponent_unique hp z h this, add_sub_cancel_right]
omit hp z
variable {φ : ℕ → ℂ_[p]} {ρ : ℝ}
theorem norm_coeff_mul_pow_le_inv_pow (h : Bd φ ρ) (n : ‖x‖ ≤ ρ) (k : ℕ) : ‖φ k * x ^ k‖ ≤ (p : ℝ)⁻¹ ^ k := by
  have := k1_p1 (p := p)
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity), norm_mul, norm_pow, mul_assoc, ← mul_pow, mul_comm ‖x‖]
  exact (by gcongr : _ ≤ ‖φ k‖ * (p * ρ) ^ k).trans (h.2 k)
theorem summable_coeff_mul_pow_of_norm_le (h : Bd φ ρ) (n : ‖x‖ ≤ ρ) : Summable fun k => φ k * x ^ k :=
  .of_norm_bounded (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ k1_p1)) (norm_coeff_mul_pow_le_inv_pow h n)
theorem k1_th (h : Bd φ ρ) (o : 0 ≤ ρ) : Bd (th φ) ρ := ⟨by simp [th], fun k => le_trans (by
  rw [th, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ k)) (by positivity)) (h.2 k)⟩
theorem k1_sr (h : Bd φ ρ) (n : ‖x‖ ≤ ρ) (f : ∀ k, σ • φ k = φ k) : σ • ser φ x = ser φ (σ • x) :=
  ((summable_coeff_mul_pow_of_norm_le h n).map_tsum (galoisExtendCompletion σ) (galoisExtendCompletion_continuous σ)).trans (tsum_congr fun k => by rw [← padicAbsGalois_smul_def, padicComplex_galois_smul_mul₂, padicComplex_galois_smul_pow, f])
theorem norm_ser_le_inv (h : Bd φ ρ) (n : ‖x‖ ≤ ρ) : ‖ser φ x‖ ≤ (p : ℝ)⁻¹ := IsUltrametricDist.norm_tsum_le_of_forall_le fun k => by
  rcases k with _ | k
  · simp [h.1]
  · exact (norm_coeff_mul_pow_le_inv_pow h n _).trans (pow_le_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ k1_p1).le k.succ_ne_zero)
end ProPGrothendieck.CurvesOverTowers

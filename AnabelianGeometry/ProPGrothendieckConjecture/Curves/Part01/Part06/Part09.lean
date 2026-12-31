import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part22
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part20
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial Topology
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition co_bd lt_sq_of_sub_one_le_mul co_re co_m eventually_pow_dvd_nhds_zero norm_pow_sub_le_inv_and_valuation_pow co_j co_M co_ap dvd_appr_one_of_dvd co_cl co_c2 characterValueIs ultrametric_norm_add_lt₇ ultrametric_norm_add_le₃ ultrametric_norm_sub_lt₄ norm_sub_le_of_norm_le_of_norm_le norm_pow_le_one_of_norm_le_one₃ norm_pow_sub_pow_le_norm_sub₇ norm_pow_sub_sub_pow_sub_pow_le exists_padicAlgCl_norm_sub_lt norm_mul_le_right_of_norm_le_one)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]

theorem eq_of_pow_eq_one_of_norm_sub_lt_one {a b : Qb p} {n : ℕ} (h : ¬ p ∣ n) (ha : a ^ n = 1) (hb : b ^ n = 1) (l : ‖a - b‖ < 1) : a = b := by
  have b1 := r2_n1 (by rintro rfl; simp at h) hb
  have b0 : b ≠ 0 := fun e => by simp [e] at b1
  exact eq_of_div_eq_one (eq_one_of_pow_eq_one_of_norm_sub_one_lt₄ h (by rw [div_pow, ha, hb, div_one]) (by rwa [div_sub_one b0, norm_div, b1, div_one]))

variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {ζ : ℕ → Qb p} {τ : Y.Q →* Multiplicative ℤ_[p]} {W : ValuationSubring T.KK} {U : Subgroup Y.Q} {E : Y.Q → ℤ_[p]}

end ProPGrothendieck.CurveTowers.A.P

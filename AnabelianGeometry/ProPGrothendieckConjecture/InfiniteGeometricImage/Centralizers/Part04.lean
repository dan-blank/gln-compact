import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.Main
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part03

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {V : Type} [NormedAddCommGroup V] [IsUltrametricDist V] [Module ℤ_[p] V] [NormSMulClass ℤ_[p] V] {r : ℝ} {A B : Module.End ℤ_[p] V}
variable (r A) in
def IsCloseToIdentity : Prop := r ≤ ‖(p : ℤ_[p])‖ ^ 2 ∧ ∀ v, ‖A v - v‖ ≤ r * ‖v‖
theorem k2_p : 0 < ‖(p : ℤ_[p])‖ ∧ ‖(p : ℤ_[p])‖ < 1 := ⟨norm_pos_iff.2 (NeZero.ne _), (PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl⟩
theorem k2_u {a b : V} {ε : ℝ} (h : ‖a‖ ≤ ε) (k : ‖b‖ ≤ ε) : ‖a + b‖ ≤ ε := (IsUltrametricDist.norm_add_le_max a b).trans (max_le h k)
omit [NormSMulClass ℤ_[p] V] in
theorem IsCloseToIdentity.le (a : IsCloseToIdentity r A) (v) : ‖A v‖ ≤ ‖v‖ := sub_add_cancel (A v) v ▸ k2_u ((a.2 v).trans (mul_le_of_le_one_left (norm_nonneg _) (a.1.trans (pow_le_one₀ k2_p.1.le k2_p.2.le)))) le_rfl
variable (r0 : 0 ≤ r)
include r0
theorem IsCloseToIdentity.mul (a : IsCloseToIdentity r A) (b : IsCloseToIdentity r B) : IsCloseToIdentity r (A * B) := ⟨a.1, fun v => sub_add_sub_cancel (A (B v)) (B v) v ▸ k2_u ((a.2 _).trans (mul_le_mul_of_nonneg_left (b.le v) r0)) (b.2 v)⟩
end
theorem continuous_padicInt_toZMod₄ : Continuous (PadicInt.toZMod (p := p)) := IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun x => ⟨Metric.ball x 1, Metric.isOpen_ball, by simp, fun y m =>
  sub_eq_zero.1 ((map_sub _ y x).symm.trans (PadicInt.ker_toZMod.ge (PadicInt.mem_nonunits.2 (mem_ball_iff_norm.1 m))))⟩)
end ProPGrothendieck.SO.C

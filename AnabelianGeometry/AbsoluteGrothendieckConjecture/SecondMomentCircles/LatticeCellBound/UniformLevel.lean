import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.LatticeDistributions
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.PrincipalUnits
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.OrbitSums

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem toZModPow_eq_iff_norm_le_invPrimePow (n : ℕ) (a b : ℤ_[p]) :
    PadicInt.toZModPow n a = PadicInt.toZModPow n b ↔ ‖a - b‖ ≤ InvPrimePow₂ p n := by
  rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]

theorem toZMod_cont (n : ℕ) : Continuous (PadicInt.toZModPow (p := p) n) := by
  rw [← IsLocallyConstant.iff_continuous, IsLocallyConstant.iff_isOpen_fiber]
  intro b
  have e : (PadicInt.toZModPow (p := p) n) ⁻¹' {b} =
      Metric.closedBall ((((b.val : ℕ) : ℤ_[p]))) (InvPrimePow₂ p n) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_closedBall, dist_eq_norm]
    rw [← toZModPow_eq_iff_norm_le_invPrimePow, map_natCast, ZMod.natCast_zmod_val]
  rw [e]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos hp0 _).ne'

end
end AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound

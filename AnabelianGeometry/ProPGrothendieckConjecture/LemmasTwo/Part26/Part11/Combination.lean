import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Basic
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part23

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open IntermediateField ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)
theorem g0_of (tt : TT) (fx : FX) (gs : FixedClassesGiveGoodModel) (sm : ExtensionAuxiliaryStatement) : G0 := by
  intro p _ g Ω P _ _ _ _ _ _ _ _ _ M h p2 gn mc l l' hl hl' n n' b b' i i'
  obtain ⟨⟨t, m, tr, d⟩, c⟩ := tt p g Ω P M h p2 gn mc
  obtain ⟨x, e⟩ := gs p Ω M l l' t m mc.1 tr hl.out hl'.out n n' (d.trans_lt b) ((Nat.mul_le_mul_left l d).trans_lt b')
    (fx p g Ω P M h p2 gn mc l ⊤ M n ⟨le_rfl, fun s => iff_of_true trivial fun z o => s.1.commutes ⟨z, o⟩⟩ i) fun y k =>
      let ⟨O, a, u⟩ := c l hl.out.ne_zero y k; fx p g Ω P M h p2 gn mc l' O _ n' u (i' O _ a u)
  exact sm p Ω M x p2 mc.1 e
theorem eventually_norm_le_one_of_isAlgebraic {κ : Type} [Field κ] {z : κ} (a : IsAlgebraic ℤ z) : ∀ᶠ p in Filter.atTop, ∀ (_ : Fact (Nat.Prime p)) (ι : κ →+* Qb p), ‖ι z‖ ≤ 1 := by
  obtain ⟨N, n, i⟩ := a.exists_integral_multiple
  filter_upwards [Filter.eventually_gt_atTop N.natAbs] with p o hp ι
  have u : ‖(N : Qb p)‖ = 1 := by
    rw [← map_intCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
    exact (Padic.norm_int_le_one N).eq_of_not_lt fun w => (Nat.le_of_dvd (Int.natAbs_pos.2 n) (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 w))).not_gt o
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((i.map ι.toIntAlgHom).tower_top (A := G.unitBallValuationSubring₂ p))
  have w : ‖ι (N • z)‖ ≤ 1 := (show y.1 = ι (N • z) from e) ▸ y.2
  rwa [zsmul_eq_mul, map_mul, map_intCast, norm_mul, u, one_mul] at w
end ProPGrothendieck.MotivicMarkedExtensions.T1.K

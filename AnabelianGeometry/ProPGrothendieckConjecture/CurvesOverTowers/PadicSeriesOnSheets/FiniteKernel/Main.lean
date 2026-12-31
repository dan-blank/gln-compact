import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.FiniteKernel.AllCurves
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.AdditiveMaps.Main
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.InertiaAction.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Levels
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.AffineCurve.PrincipalMultiples
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.AffineCurve.Extension
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.Finiteness.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.WildInertia

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A U : CurveWithCusps X} {N q : ℕ} {χ : X.Au → ZMod N} (hχ : A.IsHomExtendedByZero (pure 0) χ) (le : A.IsCoveringWithSameCusps U) (hU : ∀ s, s ∈ U.J ↔ s ∈ A.J ∧ χ s = 0)
include hχ le hU
theorem ncard_torsion_fixed_pow_eq_pow (lv : ∀ H, A.IsCoveringGroup H → ∃ A₁, A.IsCoveringWithSameCusps A₁ ∧ A₁.J = H) {k c : ℕ} (ek : A.RankCuspCondition k c) (hq : q.Prime) (nd : ¬ q ∣ N) {o : A.J} (o1 : χ o = 1) {ρ : A.J →* Module.End ℤ (s5D U q)} (hρ : ∀ g x, (ρ g x).1 = cj RatModInt₂ g.1 x.1)
    (d : ℕ) (hd : d ∣ N) : {x : s5D U q | q • x = 0 ∧ (ρ o ^ d) x = x}.ncard = q ^ (k * d + c) := by
  have om := o.2
  have hc := s5_cm (ZMod.castHom hd (ZMod d)).toAddMonoidHom hχ
  obtain ⟨-, -, c1, c2⟩ := additiveMap_pure_zero_iff.1 hc
  obtain ⟨B, lB, eB⟩ := lv ((monoidHomOfAdditiveMap hc.1).ker.map A.J.subtype) ⟨Subgroup.map_subtype_le _, s5_gm (s5_gi (curveGroup_mem_near_one A) c1) fun s k => ⟨⟨s, k.1⟩, k.2, rfl⟩, fun V v n s m e => ⟨⟨s, m⟩, c2 V v n s m e, rfl⟩⟩
  have ix : B.J.relIndex A.J = d := by
    have su : Function.Surjective (monoidHomOfAdditiveMap hc.1) := fun z => by
      obtain ⟨c, e⟩ := ZMod.intCast_surjective z.toAdd
      exact ⟨o ^ c, (additiveMap_zpow hc om c).trans (.trans (by simp [o1, ZMod.cast_one hd]) e)⟩
    rw [eB, Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective A.J.subtype_injective, Subgroup.index_ker, MonoidHom.range_eq_top.2 su, Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hB : ∀ s, s ∈ B.J ↔ s ∈ A.J ∧ ZMod.castHom hd (ZMod d) (χ s) = 0 := fun s => by
    rw [eB]
    refine ⟨?_, fun a => ⟨⟨s, a.1⟩, a.2, rfl⟩⟩
    rintro ⟨t, a, rfl⟩
    exact ⟨t.2, a⟩
  have e := (ncard_torsion_ratModInt_hom_eq_ncard_zmod_hom B (pow_pos hq.pos 1)).trans (ek q hq 1 B lB)
  rw [pow_one q, one_mul, ix] at e
  rw [← map_pow ρ o d]
  refine (s5_im _).trans (.trans (congrArg Set.ncard (Set.ext fun h => ⟨?_, fun a => ?_⟩)) ((s5_lev hχ le hU hq nd om o1 hd lB hB).trans e))
  · rintro ⟨a, b, c⟩
    exact ⟨a.1, congrArg Subtype.val b, (hρ (o ^ d) ⟨h, a⟩).symm.trans (congrArg Subtype.val c)⟩
  · exact ⟨⟨a.1, 1, by rw [pow_one, a.2.1]⟩, Subtype.ext a.2.1, Subtype.ext ((hρ (o ^ d) _).trans a.2.2)⟩
end
end ProPGrothendieck.CurvesOverTowers

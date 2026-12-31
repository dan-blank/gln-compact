import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.HypothesesFromConverse
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.LocalEquivalence

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms
variable (p : ℕ) [Fact p.Prime]

theorem isomorphism_hypotheses_hold : In p := hypotheses_of_localTheoremConverse p (CurveSurfaceGroup.localTheoremConverse_holds₄ p)
theorem riemannHurwitzWithPoints_holds : RiemannHurwitzWithPoints := curveIso_riemannHurwitz_with_points
theorem towerProperty_holds₅ : TowerProperty p := towerProperty_deduced (isomorphism_hypotheses_hold p)
theorem curveGivesTower_holds₄ : CurveStatement p := curveGivesTower_deduced (isomorphism_hypotheses_hold p)
theorem groupIsoFromFieldIsoPosCusps_holds : GroupIsoFromFieldIsoPosCusps p := groupIsoFromFieldIsoPosCusps_deduced (isomorphism_hypotheses_hold p)
theorem curveDescentPosCusps_holds : CurveDescentPosCusps p := curveDescentPosCusps_deduced (isomorphism_hypotheses_hold p)
theorem localTheoremPositiveCusps_holds : LocalTheoremPositiveCusps p := localTheoremPositiveCusps_deduced (isomorphism_hypotheses_hold p) (anyGenus_localTheorem p)
theorem centralisers_torsion_holds : Zen_Cut p := centralisers_torsion_deduced (isomorphism_hypotheses_hold p)
theorem place_stabilisers_holds : Plc_Cut p := place_stabilisers_deduced (isomorphism_hypotheses_hold p)
theorem cuspSectionOpenSubgroup_holds : CuspSectionOpenSubgroup p := cuspSectionOpenSubgroup_of_hypotheses (isomorphism_hypotheses_hold p)
theorem field_isomorphisms_holds : Fun_Cut p := field_isomorphisms_deduced (isomorphism_hypotheses_hold p)
theorem stableOpenNormalSubgroups_holds : StableOpenNormalSubgroups₂ p := stableOpenNormalSubgroups_deduced (isomorphism_hypotheses_hold p)
theorem tower_restriction_holds : Res_Cut p := tower_restriction_deduced (isomorphism_hypotheses_hold p)

end AbsoluteGrothendieck.ProPCurveIsomorphisms

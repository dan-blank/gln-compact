import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.BranchPoints
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.GroupAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.LargeConstantField
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.SemilinearAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.UnramifiedCoverValues
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.CanonicalGenerators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.Free
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.CappingQuotient
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.CuspValues
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.SemilinearInertiaGenerator
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.SymplecticBasis
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.ProPMarking
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.CupProductNondegenerate
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.InnerAutomorphisms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.Quotients
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.ZeroOrOne
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TsenAndLineGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.Main

namespace AbsoluteGrothendieck.CurveSurfaceGroup

theorem w86_Big : Big_Cut := large_constant_extension_holds
theorem w86_Lay : Lay_Cut := layer_statement_holds
theorem w86_Inn : Inn_Cut := innerAutomorphisms_holds
variable (p : ℕ) [Fact p.Prime]

theorem curveGroup_hypotheses_hold : In p := ⟨PuncturedLineInertia.riemannRochSpaceReduction_holds₂ p, PuncturedLineInertia.freeness_holds₅ p, PuncturedLineInertia.proPPadicPowers_holds₂ p, PuncturedLineInertia.HodgeTateDescent.puncturedLineGroup_langFixedVectorBasis⟩
theorem tateAlgebraLinearDivision_holds : DivisibilityStatement p := degree_zero_divisible_of_large_constants p w86_Big
theorem inertia_image_finite_pGroup_holds : Pow_Cut p := inertia_image_finite_pGroup p
theorem kummer_characters_holds₂ : Kch_Cut p := kummer_characters p
theorem curveGroupExists_holds : CurveGroupExists p := curveGroupExists_of_kummer p
theorem cuspCharacterValues_holds : CuspCharacterValues p := cuspCharacterValues_of_linearDivision p (tateAlgebraLinearDivision_holds p)
theorem curveGroup_freeness_holds : FreenessStatement p := fr_free p (curveGroup_hypotheses_hold p) (inertia_image_finite_pGroup_holds p) (kummer_characters_holds₂ p) (curveGroupExists_holds p) (tateAlgebraLinearDivision_holds p)
theorem capping_quotient_holds : Cap_Cut p := fr_cap p (inertia_image_finite_pGroup_holds p) (curveGroupExists_holds p)
theorem padic_cusp_character_values_holds : CuspValuesPadicIntStatement p := padic_cusp_character_values p
theorem surfaceGroup_marking_holds : Mk_Cut p := fr_mk p (inertia_image_finite_pGroup_holds p)
theorem w86_Sec : Sec_Cut p := semilinear_action_closure_holds p
theorem w86_Rho : Rho_Cut p := curve_group_action_holds
theorem cupProductNondegenerate_holds : CupProductNondegenerate p := wt_cup p
theorem markingTheorem_holds₄ : MarkingTheorem p := mk_mark p
theorem w86_Quo (hp : p ≠ 2) : Quo_Cut p := wt_quo p hp
theorem weightsZeroOrOne_holds : WeightsZeroOrOne p := weights_zero_or_one p
theorem w86_B : as_B p := ⟨curveGroupExists_holds p, inertia_image_finite_pGroup_holds p, cuspCharacterValues_holds p, curveGroup_freeness_holds p, cupProductNondegenerate_holds p, markingTheorem_holds₄ p, capping_quotient_holds p, padic_cusp_character_values_holds p,
  w86_Lay, w86_Sec p, w86_Rho p, surfaceGroup_marking_holds p, w86_Inn, w86_Quo p, weightsZeroOrOne_holds p⟩
theorem curveGroupTypeLe_holds : CurveGroupTypeLe p := curveGroupTypeLe_of_markingTheorem (curveGroupExists_holds p) (cuspCharacterValues_holds p) (curveGroup_freeness_holds p) (cupProductNondegenerate_holds p) (markingTheorem_holds₄ p)
theorem rankFormula_of_coreStatement (h : CoreStatement₂ p) : RankFormula p := as_rank (w86_B p) h
theorem curveGroupMarkedType_of_coreStatement₂ (h : CoreStatement₂ p) : CurveGroupMarkedType p := curveGroupMarkedType_of_coreStatement (w86_B p) h
theorem homologyHodgeTateWeightsLeOne_of_coreStatement (h : CoreStatement₂ p) : HomologyHodgeTateWeightsLeOne p := as_le (w86_B p) h
theorem localTheoremConverse_of_coreStatement (h : CoreStatement₂ p) : CurveGroupLocalTheoremConverse p := as_conv (curveGroup_hypotheses_hold p) (w86_B p) h
end AbsoluteGrothendieck.CurveSurfaceGroup

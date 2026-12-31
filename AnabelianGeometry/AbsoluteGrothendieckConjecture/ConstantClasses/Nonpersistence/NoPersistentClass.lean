import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.ConstantClassStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.DataConstruction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostOrthogonalBases.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostOrthonormalBasis.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.GaussPoint.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedCocycles.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedCocycles.CocycleLimit
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AxLemma.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.JetCocycleTriviality.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.InvariantFrame.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostInvariantSmall.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BaseExistence.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.TateBound.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BaseProperties.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneRestriction.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.CharacterDiscRestriction.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.ConstantClassGroup.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.DifferentialCommutation.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.DifferentialCommutation.ActionCommutesDifferential
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSplitting.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Jets.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.ConstantTermLift.Main

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem w73_Inv : Inv_Cut p :=
  InvariantFrame.invariantFrame_of_cocycleTrivialModPow p Orth.or_main AlmostOrthonormalBasisLattice.tateModuleAlmostOrthonormalBasis_holds BoundedCocycles.cc_main BoundedCocycles.cc_lam (JetCocycleTriviality.cocycleTrivialModPow_holds p) (Free.fr_main p)
theorem gramInverseNormBound_holds : GramInverseNormBound p := BoundedBasis.boundedBasis_of_orthogonality p Orth.or_main (AlmostInvariantSmall₂.almostInvariantSmall_holds p)
theorem lineBounds_holds : Line_Cut p := Line.lineBounds_of_almostOrthonormalBasis p GaussPointExistence₂.gaussPoint_exists AlmostOrthonormalBasisLattice.tateModuleAlmostOrthonormalBasis_holds
theorem constantClassBaseProperties_holds : ConstantClassBaseProperties p := Bp.baseProperties_of_tateBound p AxLemma₂.ax_lemma_isometry_group (Tf.tateBound_holds p)
theorem w73_Build (H : Hyp p) : Build_Cut p :=
  Top.build_of H (BaseExistence₃.baseExistence_holds p) (constantClassBaseProperties_holds p) (Onp.op_main p) Ona.characterDiscRestriction_holds
    (Grp.gr_of p (Tf.tateBound_holds p) (constantClassBaseProperties_holds p) (Onp.op_main p) Ona.characterDiscRestriction_holds) (DifferentialCommutation.action_commutes_deriv p) (DifferentialCommutation.actionCommutesWithDifferential_holds p)
    (Norm.planeSpectralNorm_holds p) (Lg.planeSplittingProjectorBound_holds₂ p) (Jets.jetsAtOrigin_holds p) (Dual.planeDuality_holds p) (Lft.lt_main p)
theorem constantClassDimensionBoundOfHypotheses_holds : ConstantClassDimensionBoundOfHypotheses p := fun H =>
  Top.constantClassDimensionBound_of_parts H.2.2.2.2.2.1 H.2.2.2.2.2.2.2.2.2.1 H.2.2.2.2.2.2.2.2.1 (w73_Build p H) (w73_Inv p) (gramInverseNormBound_holds p)
    (lineBounds_holds p)
theorem multiplicityDropsOfStep_holds : MultiplicityDropsOfStep p := fun H hS =>
  Top.multiplicityDrops_of_dimensionBound H.2.2.2.2.2.1 H.2.2.2.2.2.2.2.2.2.1 hS (constantClassDimensionBoundOfHypotheses_holds p H)
theorem noConstantClassOfStep_holds : NoConstantClassOfStep p := fun H hS => Top.familyContainsLevel_of_multiplicityDrops H.2.2.2.2.2.2.2.2.2.1 (multiplicityDropsOfStep_holds p H hS)

end AbsoluteGrothendieck.ConstantClassPlane

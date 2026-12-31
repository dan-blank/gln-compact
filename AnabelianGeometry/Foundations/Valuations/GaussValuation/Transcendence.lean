import AnabelianGeometry.Foundations.Curves.Shafarevich.IsomorphicReductions
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.PencilDerivations
import AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.AbsoluteGaloisGroup.Hermite
import AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.Cyclotomic.FrobeniusPowers
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.RebasedAction
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.WitnessLifting
import AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.NonInnerCorner
import AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.ConjugationAutomorphism
import AnabelianGeometry.Foundations.Curves.LimitField.PlaceRestriction
import AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Constants
import AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Main
import AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.ContinuousProjections
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois
import AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerators.Conjugates
import AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField
import AnabelianGeometry.Foundations.Families.MarkedCurves.TwistedConstants
import AnabelianGeometry.Foundations.Families.TowerTransport.EqualFieldsGaloisGroups
import AnabelianGeometry.Foundations.Families.MarkedCurves.Statements
import AnabelianGeometry.Foundations.Families.MarkedCurves.GaloisActionOnPlaces
import AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.Lemmas
import AnabelianGeometry.Foundations.Valuations.DecompositionGroup.FiniteResidueField
import AnabelianGeometry.Foundations.Valuations.DecompositionGroup.RootCongruence
import AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.KummerInduction
import AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.Main
import AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.FrattiniIndexBound
import AnabelianGeometry.Foundations.MagnusExpansion.SurfaceMagnusMap
import AnabelianGeometry.Foundations.MagnusExpansion.RankThreeDigitSymbols
import AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.UniqueExtension
noncomputable section
open Classical Polynomial
namespace PadicSections.G.NoDefectTranscendence
open PadicSections.B PadicSections.V IsLocalRing

theorem val_one_of {E : Type} [Field E] (W : ValuationSubring E) {z : E} (hz : z ≠ 0) (h1 : z ∈ W) (h2 : z⁻¹ ∈ W) :
    W.valuation z = 1 := by
  have hU : IsUnit (⟨z, h1⟩ : W) :=
    ⟨⟨⟨z, h1⟩, ⟨z⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ hz), Subtype.ext (inv_mul_cancel₀ hz)⟩, rfl⟩
  exact (W.valuation_eq_one_iff _).mp hU

end PadicSections.G.NoDefectTranscendence

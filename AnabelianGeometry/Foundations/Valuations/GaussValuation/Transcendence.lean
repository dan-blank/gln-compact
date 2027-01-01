import AnabelianGeometry.Foundations.Curves.Shafarevich.IsomorphicReductions
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.WordsSymbolsDigits
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.UnipotentModFrattini
import AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.NonInnerCorner
import AnabelianGeometry.Foundations.Curves.LimitField.PlaceRestriction
import AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Main
import AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.ContinuousProjections
import AnabelianGeometry.Foundations.Families.BackAndForthGluing.Defs
import AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois
import AnabelianGeometry.Foundations.Families.MarkedCurves.TwistedConstants
import AnabelianGeometry.Foundations.Families.TowerTransport.EqualFieldsGaloisGroups
import AnabelianGeometry.Foundations.Families.MarkedCurves.Statements
import AnabelianGeometry.Foundations.Valuations.DecompositionGroup.RootCongruence
import AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExtension
import AnabelianGeometry.Foundations.Curves.ConstantExtension.LinearDisjointness
import AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochDimension
import AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.ValuationLemmas
import AnabelianGeometry.Foundations.Curves.ConstantExtension.ResidueEmbedding
import AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochVanishing
import AnabelianGeometry.Foundations.Curves.FunctionDegree.DivisorDegree
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.PlaceDegree
import AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.RiemannRochHypotheses
import AnabelianGeometry.Foundations.Curves.Specialization.SecondGeneratorDegree
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.FrattiniIndexBound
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

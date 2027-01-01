import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.CurveWithGaloisAction
import AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import AnabelianGeometry.Foundations.Curves.UnramifiedCovers.IntermediateCover
import AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.DegreeOnePlace
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.Constants
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamificationStatements
import AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Divisors
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamification
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerUnramified
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerDegree
import AnabelianGeometry.Foundations.Curves.CartierOperator.LocalDifferentials
import AnabelianGeometry.Foundations.Curves.CartierOperator.KernelAndOrders
import AnabelianGeometry.Foundations.Curves.CartierInjectivity.CoefficientOrder
import AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionGeometric
import AnabelianGeometry.Foundations.WildCovers.FunctionFields.PlacesAndForms
import AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.OrderMultiplicative
import AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.Main
import AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.LatticePrincipalIdealRing
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import AnabelianGeometry.Foundations.LocalFields.Teichmuller.ResidueField
import AnabelianGeometry.Foundations.Curves.PointSplitting.ValuationRingLocalization
import AnabelianGeometry.Foundations.Curves.FunctionFieldData.Defs
import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteOverRational
import AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.Defs
import AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.CongruenceApproximation
import AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.FiniteLevelMonoid
import AnabelianGeometry.Foundations.Statements.DigitWordLemma.GenerationData
import AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.FixingSubgroupIndex
import AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.StableSubfield
import AnabelianGeometry.Foundations.Curves.SClassGroup.Finite
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.PicardTorsionComparison
import AnabelianGeometry.Foundations.Analysis.Equidistribution.WeylCriterion
import AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.PoleFiltration
import AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.InfinityExistence
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Degree02
import AnabelianGeometry.Foundations.Valuations.ExtensionsOfValuationRings.ConjugacyAndApproximation
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus
import AnabelianGeometry.Foundations.Families.UltraproductLimits.Isomorphism
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section E0

variable {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))

def TowerAutPairSubgroup : Subgroup (HE.GK K × RingAut (MarkedLineTower l a)) where
  carrier := {x | FixesLineCoordinate l a x.2 ∧ ∀ y : HE.Cl K, x.2 (cM l a y) = cM l a (x.1 y)}
  one_mem' := ⟨rfl, fun _ => rfl⟩
  mul_mem' := fun {x z} hx hz => by
    refine ⟨?_, fun y => ?_⟩
    · show x.2 (z.2 (tM l a)) = tM l a
      rw [hz.1, hx.1]
    · show x.2 (z.2 (cM l a y)) = cM l a (x.1 (z.1 y))
      rw [hz.2, hx.2]
  inv_mem' := fun {x} hx => by
    refine ⟨?_, fun y => ?_⟩
    · show x.2.symm (tM l a) = tM l a
      rw [RingEquiv.symm_apply_eq, hx.1]
    · show x.2.symm (cM l a y) = cM l a (x.1.symm y)
      rw [RingEquiv.symm_apply_eq, hx.2, AlgEquiv.apply_symm_apply]

abbrev TowerAutPairGroup : Type := ↥(TowerAutPairSubgroup l a)

def towerPairEmbedding (e : TowerAutPairGroup l a) : HE.GK K × (MarkedLineTower l a → MarkedLineTower l a) := (e.1.1, fun z => e.1.2 z)

@[reducible] def towerPointwiseTopology : TopologicalSpace (MarkedLineTower l a → MarkedLineTower l a) :=
  @Pi.topologicalSpace (MarkedLineTower l a) (fun _ => MarkedLineTower l a) (fun _ => ⊥)

instance towerPairGroup_topologicalSpace : TopologicalSpace (TowerAutPairGroup l a) :=
  TopologicalSpace.induced (towerPairEmbedding l a) (@instTopologicalSpaceProd _ _ _ (towerPointwiseTopology l a))

variable {l a}

end E0

end HR
end G
end PadicSections

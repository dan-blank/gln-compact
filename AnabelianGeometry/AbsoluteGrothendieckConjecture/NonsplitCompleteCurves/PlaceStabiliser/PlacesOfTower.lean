import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProducts
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.GaloisAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Theorems
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.Openness
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Abelianisation.Forms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.UniformWeights
import AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.UniqueFactorisation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionLeafModule
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafForms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.ConnectionRules
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.AssociativityTheorem
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.Lines
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Functoriality
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Jets
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.PrimitiveRow
import AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.GenericRank.Attained
import Mathlib.LinearAlgebra.Dimension.Localization
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ClassNonvanishing.DifferenceEquation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.OneRelator.Corestriction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.Corestriction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.PadicDivision
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DiscriminantExponent.Localization
import Mathlib.Tactic.Module
import Mathlib.RingTheory.Localization.Integer
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.GroupDeterminant
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Valuation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Pushforward
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.RelatorCrossedHoms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.DenseGenerators
import Mathlib.RingTheory.Finiteness.Cardinality
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.DemushkinWeights.WeightOrthogonality
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TruncatedSeries.Ring
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.FibreEigenvectors
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.TorsionTranslation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.RowsAndColumns
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.FibreLinearAlgebra
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.InertiaExtension.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.HolonomyArgument.Basic

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.PlaceStabiliser
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem sk_place (k K : Type) [Field k] [Field K] [Algebra (RatFunc k) K] [Algebra k K]
    [IsScalarTower k (RatFunc k) K] : Nonempty (Place k K) := by
  let f : Polynomial k →+* K := (algebraMap (RatFunc k) K).comp (algebraMap (Polynomial k) (RatFunc k))
  have hf : Function.Injective f := (algebraMap (RatFunc k) K).injective.comp (RatFunc.algebraMap_injective k)
  let e : Polynomial k ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let g : f.range →+* k := (Polynomial.evalRingHom 0).comp e.symm.toRingHom
  obtain ⟨V, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker g) (RingHom.ker_ne_top g)
  have hx : f Polynomial.X ∈ V.nonunits := h2 ⟨e Polynomial.X, by
    show g (e Polynomial.X) = 0
    simp [g], rfl⟩
  have hx0 : f Polynomial.X ≠ 0 := fun h => Polynomial.X_ne_zero (hf (h.trans (map_zero f).symm))
  refine ⟨⟨V, fun c => ?_, fun h => ?_⟩⟩
  · refine h1 ⟨Polynomial.C c, ?_⟩
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) K, IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k)]
    rfl
  · rw [← inv_inv (f Polynomial.X)] at hx
    rcases V.inv_mem_nonunits_iff.1 hx with h3 | h3
    · exact hx0 (inv_eq_zero.1 h3)
    · exact h3 (h ▸ trivial)

variable {p : ℕ} [Fact p.Prime] {X : Base p} 

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.PlaceStabiliser

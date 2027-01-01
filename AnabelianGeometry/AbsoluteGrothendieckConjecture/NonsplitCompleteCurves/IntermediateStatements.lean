import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.Statement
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
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Sec_Cut : Prop := ∀ (X : Base p) (A : ClosedSurfaceGroupGalois.L0.Arith X) (T : ClosedSurfaceTowers.CrossedProductTowers.Pre A),
    ∃ (G3 : Subgroup (padicAbsGaloisGroup p)) (s : G3 →* ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct A), IsOpen (G3 : Set (padicAbsGaloisGroup p)) ∧ Continuous s ∧
      ∀ σ : G3, (((s σ).right : A.G1) : padicAbsGaloisGroup p) = σ
def Trf_Cut : Prop := ∀ (X X' : Base p) (A : ClosedSurfaceGroupGalois.L0.Arith X) (A' : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Arith X') (φ : X.F ≃* X'.F),
    Continuous φ → (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ (τ : A.G1) (τ' : A'.G1),
      (τ : padicAbsGaloisGroup p) ∈ U → (τ' : padicAbsGaloisGroup p) = τ → ∃ u : X'.F, ∀ y : X.F, φ (A.ρ1 τ y) = u * A'.ρ1 τ' (φ y) * u⁻¹) →
    (∀ T : ClosedSurfaceTowers.CrossedProductTowers.Pre A, T.Tower → ∃ T' : AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.Pre A', T'.Tower) ∧ (ClosedSurfaceTowers.Pts A → AbsoluteGrothendieck.ClosedSurfaceTowers.Pts A')
def Dsc_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (G3 : Subgroup (padicAbsGaloisGroup p)) (ρ3 : G3 →* MulAut π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → 2 ≤ g → SmoothCurveNoNode.Sct π (MulEquiv.refl π.ker) ρ3 →
    IsCurve1 p ρ3 (Fin.elim0 : Fin 0 → π.ker) g → CrossedProductExtension.IsCurveE p π.ker.subtype π (Fin.elim0 : Fin 0 → π.ker) g
def Dsc_Of : Prop := CurveGroupIsomorphisms.Desc p True → Dsc_Cut p
def Conv_Of : Prop := AbsoluteGrothendieck.ClosedSurfaceTowers.N.SmoothCurveGroupNoNode p → LocalConverseProPExtension p

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct

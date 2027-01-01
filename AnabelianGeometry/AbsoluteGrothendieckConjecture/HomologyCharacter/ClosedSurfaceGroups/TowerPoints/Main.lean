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
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.Statements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.GaloisAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.Openness
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CrossedProducts.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.TowerPoints.Statement

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Du.dc_Dat
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Du.dc_Dat
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.WeightOneFormsA.independentEigensectionFamily
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.WeightOneFormsA.independentEigensectionFamily
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Cap
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Cap
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Ctx
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Mod
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Pt
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Step
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Sym
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Tr
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Pd.PDc
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Pd.PDc
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Pr.He
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Pr.He
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Ctx
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Mod
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Pt
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Step
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Sym
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Tr
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.W71.Fn.fn_Set
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.W71.Fn.fn_Set
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.W72.Sex.actionClosedPredicate
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.W72.Sex.actionClosedPredicate
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.ConstantClassPlane
export _root_.AbsoluteGrothendieck.ConstantClassPlane (g1 g2)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.ConstantClassPlane
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.LocalPropertyB
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.LocalPropertyB
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.LocalPropertyD
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.LocalPropertyD
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Src
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Src
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms.InC
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms.InC
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms.InG
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms.InG
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.W71.Fn.fn_Set
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.W71.Fn.fn_Set
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.W72.Sex.actionClosedPredicate
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.W72.Sex.actionClosedPredicate
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.UnramifiedTowerOpen
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.UnramifiedTowerOpen
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.Cv.cv_H
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.Cv.cv_H
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.Pt
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerFormsPoints
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerFormsPoints
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Du.dc_Dat
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Du.dc_Dat
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Ex.independentEigensectionFamily
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Ex.independentEigensectionFamily
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Base
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Cap
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Cap
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Ctx
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Mod
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Mod (up)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Mod.R
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Mod.R
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Pt
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Pt (up)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Pt.E
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Pt.E
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Pt.T
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Pt.T
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Pt.m
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Pt.m
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Pt.up
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Pt.up
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Step
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Sym
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Tr
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Pd.PDc
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Pd.PDc
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Pd.PDc.d
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Pd.PDc.d
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Pd.PDc.m
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Pd.PDc.m
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Pr.He
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Pr.He
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0.Ctx
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0.Mod
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0.Pt
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0.Pt.E
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0.Pt.E
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0.Pt.T
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0.Pt.T
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0.Step
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0.Sym
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0.Tr
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Src
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Src (up)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Src
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Src.T
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Src.T
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Src.δ
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Src.δ
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms.InC
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.Up.PointsSpecialisationsForms.InC
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.W71.Fn.fn_Set
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.W71.Fn.fn_Set
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.W72.Sex.actionClosedPredicate
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.W72.Sex.actionClosedPredicate
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.Cv.cv_H
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.Cv.cv_H
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.Pt
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.Pre0.M
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.Pre0.M
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.Pre0.x
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.Pre0.x
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.TowerFormsPoints
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.TowerFormsPoints
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.TowerFormsPoints.CrossedTowerAuxiliary₂
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.TowerFormsPoints.CrossedTowerAuxiliary₂
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Ctx
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Mod
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Pt
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Step
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Sym
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Tr
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Ctx
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Mod
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Pt
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Step
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Sym
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Tr
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Pr.He
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Pr.He
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.W71.Fn.fn_Set
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.W71.Fn.fn_Set
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.LatticeTransports.LatticeConjugation₂.actionClosedPredicate
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.LatticeTransports.LatticeConjugation₂.actionClosedPredicate
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Base
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Cap
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Cap
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Ctx
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Mod
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod (hV)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Mod.R
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Mod.R
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Pt
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Pt (E)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Pt.E
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Pt.E
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Pt.T
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Pt.T
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Pt.m
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Pt.m
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Pt.up
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Pt.up
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Step
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Step (hV)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Sym
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Tr
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Pd.PDc.d
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Pd.PDc.d
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Pd.PDc.m
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Pd.PDc.m
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Pr.He
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Pr.He
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0.Ctx
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0.Mod
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0.Pt
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.Pt (E)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0.Pt.E
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0.Pt.E
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0.Pt.T
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0.Pt.T
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0.Step
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.Step (hV)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0.Sym
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0.Tr
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Src.T
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Src.T
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Src.δ
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Src.δ
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.W71.Fn.fn_Set
export _root_.AbsoluteGrothendieck.W71.Fn.fn_Set (hL)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.W71.Fn.fn_Set
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.NonsplitLatticeTransports.NonsplitLatticeConjugation.actionClosedPredicate
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.NonsplitLatticeTransports.NonsplitLatticeConjugation.actionClosedPredicate


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceTowers.PointsAtClasses
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.TowerFormsPoints
open AbsoluteGrothendieck.L0 (Qb form GaussField₂)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0 (Ctx Mod Pt)
variable {p : ℕ} [Fact p.Prime]

theorem pt_main : ClassPointsOfHypotheses p := by
  classical
  intro hEx hCl hSp hC3 B A hH V hV _
  obtain ⟨X, rfl, -⟩ := hEx.2.2.1 B hH
  obtain ⟨M, rfl, hM⟩ := (hEx.2.2.2 X).1 V hV
  obtain ⟨-, -, e3, -, e5⟩ := (hEx.2.2.2 X).2.2 M
  obtain ⟨z, hz⟩ := e3 A hM
  obtain ⟨-, act, c, up, U1, hP, -, -, -, hU⟩ := e5 z
  obtain ⟨-, -, -, ⟨XX, hX⟩, c5, -, c7, -⟩ := hCl X M z
  have hs := hSp X A M z hz hM
  letI := AbsoluteGrothendieck.TowerFormsPoints.KY.gaussFieldAlgebraOverPadicAlgCl z.G
  let y : z.G.CC → Fin (M.d + 1) → z.G.CC := fun x j =>
    z.E x j (Classical.epsilon fun k => ∃ i, z.E x i k ≠ 0)
  refine ⟨_, _, z.G.CC, inferInstance, inferInstance, inferInstance, inferInstance, z.G.θ, XX.image y, hs,
    AbsoluteGrothendieck.TowerFormsPoints.KY.algebraicIndependent_theta_over_algClosure z.G, ?_, fun T g io hg hg0 h0 => ?_⟩
  · have h1 := c5 XX hX
    have h2 : XX.card ≤ ∑ x ∈ XX, z.m x := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun x hx => hX.1 x hx
    have h3 := Finset.card_image_le (s := XX) (f := y)
    have h4 : 2 * X.g - 2 = 2 * (X.g - 1) := by omega
    rw [Mod.R, h4, mul_left_comm] at h1
    show _ ≤ 2 * (M.V.index * (X.g - 1) + 1)
    omega
  · obtain ⟨Bs, U0, -, g1, g2, g3, g4⟩ := closedSurfaceTowers_Gens p X.toBase A T.toPre0 M.V ∅ hV (by simp)
    obtain ⟨x, q, x1, x2, x3⟩ := hC3 X A T M z g Bs (U0 ⊓ act.G) (io : T.KK →+* z.G.CC) hz hg hg0
      ⟨g1.inter hU.1, g2, g3, fun u hu => g4 u hu.1⟩
      ⟨g1.inter hU.1, inf_le_right.trans hU.2.1, fun σ hσ => hU.2.2.1 σ hσ.2, fun u hu => hU.2.2.2 u hu.2⟩
      (fun s => io.commutes s) h0
    obtain ⟨L, x0, F, hL, D, h1, hD, -, h2⟩ := AbsoluteGrothendieck.TowerFormsPoints.finiteSetInFiniteExtension_holds p (AbsoluteGrothendieck.W83.genusBound_hypotheses p).w _ z.G {io T.x} fun s hs => by
      rw [Finset.mem_singleton.mp hs]; exact x2.2.2.1
    have hx := h1 (io T.x) (by simp)
    have := (closedSurfaceTowers_Gal p X.toBase A T.toPre0 M.V hV).1
    have key : ∀ j k, z.E x j k = - D k (io T.x) / z.G.θ k * io (g j) := fun j k => by
      have k1 := ((((closedSurfaceTowers_Om p X.toBase A T M.V hV).1 _ (hs.1 j)).2 _ (hg j)).1 _ (z.c j) M.ab hP.2.2.1
        (fun _ _ => rfl) _ z.G (io : T.KK →+* z.G.CC) q L x0 F hL D x2.1 x2.2.1 hx hD x2.2.2.2).2 k
      have k2 : z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (q δ)) i k) * z.G.θ k =
          io (g j) * D k (io T.x) := by simpa using k1
      have k3 := AbsoluteGrothendieck.W83.CuspMultiplicityOne.gaussField_theta_ne_zero₄ z.G k
      have k4 : z.E x j k = - z.G.frm (z.c j) fun i => z.G.hy (fun δ => M.ab (q δ)) i k := by
        simp [Pt.E, x3, GaussField₂.frm]
      rw [k4]
      field_simp
      linear_combination -k2
    obtain ⟨k, hk⟩ := h2 _ hx x2.2.1
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hg0
    obtain ⟨x1', hx1, he⟩ := hX.2.2 x x1
    have hE : z.E x1' = z.E x := by
      funext j k
      simp only [Pt.E, ((c7 x1').2.2.2.1 x he).2]
    have hex : ∃ k, ∃ i, z.E x1' i k ≠ 0 := ⟨k, j, by
      rw [hE, key]
      exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hk) (AbsoluteGrothendieck.W83.CuspMultiplicityOne.gaussField_theta_ne_zero₄ _ k)) ((map_ne_zero io).mpr hj)⟩
    obtain ⟨i, hi⟩ := Classical.epsilon_spec hex
    have hy : ∀ j, y x1' j = _ * io (g j) := fun j => (congrFun (congrFun hE j) _).trans (key j _)
    have hne := left_ne_zero_of_mul ((hy i).symm.trans_ne hi)
    exact ⟨y x1', Finset.mem_image_of_mem _ hx1, _, fun j => by rw [hy j, inv_mul_cancel_left₀ hne]⟩

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.ClosedSurfaceTowers.PointsAtClasses

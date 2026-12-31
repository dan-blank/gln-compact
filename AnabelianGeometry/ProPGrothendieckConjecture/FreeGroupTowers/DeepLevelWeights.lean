import AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.ElementaryQuotients
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.ZeroOrOne
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightOneDimension.HalfDimension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.PreimageMarking
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂ AbsoluteGrothendieck.CurveSurfaceGroup Module
open AbsoluteGrothendieck.L0 (chi HasHodgeTateHomology)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
theorem openSubgroupTypeWithCusps_holds : OpenSubgroupTypeWithCusps p := OpenSubgroupMarkedType.openSubgroupTypeWithCusps_of_singleRelation p (CuspClassBasis.alpha_main p) (BetaCaseModular.cuspidalFormNondegenerate_holds p) (RelatorNormalForm.a3_main p)
end ProPGrothendieck.FreeGroupTowers

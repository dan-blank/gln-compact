import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.MainFromForms
import AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.Extension
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedFieldAction
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.IntegralFunctionValue
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers (Pre0 SplitWeightOneHoms closedSurfaceTowers_Gal closedSurfaceTowers_Pnt)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers (closedSurfaceTowers_Dim)
open AbsoluteGrothendieck.CrossedProductTowers (LogFormPullbackAt)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N (RamifiedPretower closedSurfaceTowers_Om1)
theorem place_iff_algebraMap_mem_and_ne_top {k M : Type} [Field k] [IsAlgClosed k] [Field M] [Algebra k M] (V : ValuationSubring M) : IsPlaceTrivialOnConstants k V ↔ (∀ c, algebraMap k M c ∈ V) ∧ V ≠ ⊤ :=
  ⟨fun h => ⟨fun c => h.2 _ (isAlgebraic_algebraMap c), h.1⟩, fun h => ⟨h.2, fun x o => let ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one k x (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible o.isIntegral)); e ▸ h.1 c⟩⟩
variable {p : ℕ} [Fact p.Prime] {X : ClosedSurfaceGroupGalois.L0.Base p} {A : CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith X} (P : RamifiedPretower A) (hD : P.D = ⊤)
include hD
omit hD
end ProPGrothendieck.AbsoluteGenusZero.N

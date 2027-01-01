import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrbits
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.CompleteCurve
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.SkolemNoether
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.FiniteIndex
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.WeightsInAnyDimension
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PolynomialFunctions.OrbitBound
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PointsOnLines
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.SpanOverGeneralPoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImagePart01
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.BallQuotientTorsion
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.FieldOfDefinition
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.SmallLifts
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.PointOverLargerField
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.FixedBasis
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.FixedFieldGenerators
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.Directions
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.FreeActionCyclic
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.DualBasis
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.AdditiveOnSubgroup
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.InducedAction
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.Frame
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.InnerGroupReducible
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.Main
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Scalars.ScalarModuloLine
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.DualNumbers.FirstOrderVanishing
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.DualBasis

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.OpenSubgroupCriterionFirstCase IntermediateField
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime]
theorem exists_integral_dual_basis_layer (Y : ClosedProPSurfaceGroup p) {O : Subgroup Y.Q} (o : IsOpen (O : Set Y.Q)) : ∃ (d : ℕ) (y : Fin d → Y.Q) (l : Fin d → Y.Q → ℂ_[p]), HyperbolicCurves.P2c O y l ∧
    ∀ i, ∃ m : O →* Multiplicative ℤ_[p], Continuous m ∧ ∀ u : O, l i u = zC p (m u).toAdd := by
  classical
  obtain ⟨n, x, hx⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 o
  obtain ⟨-, -, -, a3⟩ := (systemsCocyclesSecondHomology_holds p Y O).2 n x hx
  obtain ⟨-, z, e, s⟩ := hx
  choose l cl h1 h2 using fun i : Fin n ⊕ Fin n => FinitelyGeneratedFields.et_ex s (fun k => if i = .inl k then 1 else 0) fun k => if i = .inr k then 1 else 0
  have hl : ∀ i k, (l i (z k)).toAdd = if i = k then 1 else 0 := fun i k => by
    cases k
    exacts [h1 i _, h2 i _]
  choose t zt ht using fun i => exists_continuousTwistedCocycle_extension (ζ := 1) (c := fun u => zC p (l i u).toAdd) ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩ (continuous_zC.comp (continuous_toAdd.comp (cl i))) (by simp)
  have σ := (Fintype.equivFin (Fin n ⊕ Fin n)).symm
  refine ⟨_, x ∘ σ, t ∘ σ, ⟨fun i => ⟨show x _ ∈ O from e _ ▸ (z _).2, zt _, fun u hu => ?_, fun j => ?_⟩, fun u hu => ?_⟩, fun i => ⟨_, cl (σ i), ht _⟩⟩
  · rw [Function.comp, ht _ ⟨u, hu⟩, HyperbolicCurves.norm_padicInt_cast_padicComplex]; exact PadicInt.norm_le_one _
  · simp [e, ht, hl, Matrix.one_apply, apply_ite]
  · obtain ⟨n, e⟩ := a3 u hu
    exact ⟨n ∘ σ, fun m z => (e m z).trans (σ.sum_comp fun i => zC p (n i) * m (x i)).symm⟩
theorem exists_open_trivial_on_frattini_mod_inner {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) : ∃ U : OpenSubgroup Z.E, ∀ q, ∀ u ∈ U, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ (Z.j q * u)) := by
  obtain ⟨d, y, l, H, -⟩ := exists_integral_dual_basis_layer Y (O := ⊤) isOpen_univ
  obtain ⟨N, hN⟩ := HyperbolicCurves.exists_openSubgroup_trivialOnFrattini H isOpen_univ fun _ _ _ => Iff.rfl
  obtain ⟨cj, ij, -⟩ := Z.con
  have i1 := fun e q => (Z.inn e q).1
  have c1 e : Continuous (Z.κ e) := (continuous_action_of_conj_embedding cj ij i1).comp (.prodMk_right e)
  obtain ⟨W, hW, eW⟩ := (cj.isClosedEmbedding ij).isInducing.isOpen_iff.1 N.isOpen
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW (by
    have : (1 : Y.Q) ∈ Z.j ⁻¹' W := eW ▸ N.one_mem
    simpa using this)
  refine ⟨V.toOpenSubgroup, fun q u m => ⟨c1 _, fun _ => Iff.rfl, fun x _ => ?_⟩⟩
  obtain ⟨v, -, k⟩ := (hN _ (c1 u) fun x => eW.le (hV (show _ ∈ V.toSubgroup by
    simpa [i1, mul_assoc] using V.toSubgroup.mul_mem (V.isNormal'.conj_mem' _ m (Z.j x)) (V.toSubgroup.inv_mem m)))).2.2 x trivial
  refine ⟨v, trivial, fun f z => ?_⟩
  have a := (z.2.2.2 (q * Z.κ u x * q⁻¹) trivial q trivial).2
  have b := (z.2.2.2 q trivial (Z.κ u x) trivial).2
  rw [inv_mul_cancel_right, b, k f z] at a
  rw [map_mul, kappa_j_eq_conj, MulAut.mul_apply, MulAut.conj_apply]
  simp only [Pi.one_apply] at a
  linear_combination -a
end ProPGrothendieck.VirtuallySolubleAction

import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Coinduction
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.SO.C Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q}
theorem exists_finset_dense_subgroup_closure (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : ∃ s : Finset Y.Q, Dense (Subgroup.closure (s : Set Y.Q) : Set Y.Q) := by
  classical
  exact ⟨Finset.univ.image (Sum.elim Y.a Y.b), fun y => SurfaceGroupOuterActions.M.mk_dense (proP_surfaceGroup Y) Y.sf (Subgroup.topologicalClosure _) (Subgroup.isClosed_topologicalClosure _)
    (fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) y⟩
theorem finite_zmod_forms_of_isOpen (o : IsOpen (U : Set Y.Q)) : Finite {f : Y.Q → ZMod p // IsZeroExtendedHom U f} := by
  have : MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨s, d⟩ := exists_finset_dense_subgroup_closure Y
  obtain ⟨t, dt⟩ := V.fg_sub d o
  refine Finite.of_injective (fun f (x : t) => f.1 x.1.1) fun f g e => Subtype.ext (funext fun y => ?_)
  by_cases m : y ∈ U
  · let F (f : {f : Y.Q → ZMod p // IsZeroExtendedHom U f}) : U →* Multiplicative (ZMod p) := .mk' (fun x => ofAdd (f.1 x)) fun u v => congrArg ofAdd (f.2.2.2 _ u.2 _ v.2)
    have cl : IsClosed ((F f).eqLocus (F g) : Set U) := isClosed_eq (f := fun x : U => f.1 x) (g := fun x : U => g.1 x) (f.2.1.comp continuous_subtype_val) (g.2.1.comp continuous_subtype_val)
    have le : Subgroup.closure (t : Set U) ≤ (F f).eqLocus (F g) := (Subgroup.closure_le _).2 fun x hx => congrArg ofAdd (congrFun e ⟨x, hx⟩)
    exact ofAdd.injective (cl.closure_subset_iff.2 le (dt ⟨y, m⟩))
  · rw [f.2.2.1 y m, g.2.2.1 y m]
theorem isOpen_frattini_of_isOpen (o : IsOpen (U : Set Y.Q)) : IsOpen {y | ∀ f : Y.Q → ZMod p, IsZeroExtendedHom U f → f y = 0} := by
  have := finite_zmod_forms_of_isOpen (p := p) o
  have e : {y | ∀ f : Y.Q → ZMod p, IsZeroExtendedHom U f → f y = 0} = ⋂ f : {f : Y.Q → ZMod p // IsZeroExtendedHom U f}, f.1 ⁻¹' {0} := by ext y; simp
  rw [e]
  exact isOpen_iInter_of_finite fun f => (isOpen_discrete {0}).preimage f.2.1
variable {k : MulAut Y.Q}
end ProPGrothendieck.SO.U

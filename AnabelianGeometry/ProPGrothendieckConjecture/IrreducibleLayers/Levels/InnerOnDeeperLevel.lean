import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenKernel

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
variable {p : ℕ} [hp : Fact p.Prime]
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Group E] {J : Set Q} (l : ProPLevel p J) {κ : E →* MulAut Q}
theorem exists_action_on_level₂ (kc : ∀ e, Continuous (κ e)) (kp : IsStableUnderAction κ J) (ko : IsStableUnderAction κ l.O) : ∃ α : E →* MulAut l.Y.Q, ∀ e, Continuous (α e) ∧ ∀ c, l.In (κ e) c ↔ c = α e := by
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have : ∀ e, ∃ c : l.Y.Q →* l.Y.Q, ∀ u, c (l.q u) = l.q ⟨κ e u, ko e _ u.2⟩ := fun e =>
    ⟨l.q.liftOfSurjective l.sur ⟨l.q.comp (((κ e).toMonoidHom.comp l.O.toSubgroup.subtype).codRestrict _ fun u => ko e _ u.2),
      fun u => level_map_eq_one_of_level_eq_one l l (κ e).toMonoidHom (kc e) (kp e) (ko e) u⟩, fun u => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u⟩
  choose c hc using this
  have m : ∀ a b y, c (a * b) y = c a (c b y) := fun a b => l.sur.forall.2 fun u => by simp [hc]
  have o : ∀ y, c 1 y = y := l.sur.forall.2 fun u => by simp [hc]
  refine ⟨.mk' (fun e => (c e).toMulEquiv (c e⁻¹) (MonoidHom.ext fun y => (m ..).symm.trans (by simp [o])) (MonoidHom.ext fun y => (m ..).symm.trans (by simp [o])))
    fun a b => MulEquiv.ext (m a b), fun e => ⟨(l.con.isClosedMap.isQuotientMap l.con l.sur).continuous_iff.2
      ((l.con.comp (((kc e).comp continuous_subtype_val).subtype_mk _)).congr fun u => (hc e u).symm), fun d => ⟨fun h => funext (l.sur.forall.2 fun u => (h u _ rfl).symm.trans (hc e u).symm), ?_⟩⟩⟩
  rintro rfl u v a
  exact (congrArg l.q (Subtype.ext a)).trans (hc e u).symm
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} {j : Q →* E} (π : E →* (Ω ≃ₐ[F] Ω)) {l}
omit [IsTopologicalGroup Q] [CompactSpace Q]
end ProPGrothendieck.IR

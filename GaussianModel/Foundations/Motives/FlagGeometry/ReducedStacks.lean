import GaussianModel.Foundations.Motives.FlagGeometry.Stack
import GaussianModel.Foundations.Motives.Reductions.Basic

namespace GaussianFoundations.Flag
open Set Filter Topology Motives Integers
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {I : Type*} {S : Set Site} {v : L.Place} {a ε : ℝ}

theorem factors_redAt (v : L.Place) (a : ℝ) (S : Set Site) :
    Factors (fun Z : (Loc v a).Sub Unit => On S Z) fun Z => ∃ Q : L.Sub Unit, (Neutral Q ∧ On Sᶜ Q) ∧ redAt v a Q = Z := by
  refine ⟨isLat_class _, ⟨⟨⊥, by simp⟩, ⟨⊤, by simp⟩, ?_, ?_⟩, On.closed S _, ?_, ?_⟩
  · rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; exact ⟨_, ⟨Neutral.inf x.1 y.1, (On _).inf x.2 y.2⟩, redAt_inf x.1 y.1⟩
  · rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; exact ⟨_, ⟨Neutral.sup x.1 y.1, (On _).sup x.2 y.2⟩, redAt_sup x.1 y.1⟩
  · have : CompleteSpace {Q : L.Sub Unit // Neutral Q ∧ On Sᶜ Q} := ((closed_neutral Unit).and (On.closed Sᶜ Unit)).completeSpace_coe
    simpa [range] using (Isometry.of_dist_eq (f := fun Q : {Q : L.Sub Unit // Neutral Q ∧ On Sᶜ Q} => redAt v a Q.1) fun X Y => by
      simp [Subtype.dist_eq, dist_eq_rk, ← redAt_inf X.2.1 Y.2.1, ← redAt_sup X.2.1 Y.2.1]).isClosedEmbedding.isClosed_range
  · rintro Z _ z ⟨Q, q, rfl⟩; simpa using rk_inf_redAt z q.2

namespace IndependentSpectators
variable (K : IndependentSpectators L S I) {y y' : L.SubspaceFlag}

theorem redAt_stack (h : y.In fun X => On S X) : redAt v a (stack K.gauss y) = stack (K.gauss.map (redMap v a)) (y.map (redMap v a)) :=
  DFunLike.congr_fun ((isSpec_redMap v a).scales.map_add fun s t => redAt_inf_indep (On.indep (h s) (K.on_gauss t) K.disjoint)) 0

theorem locDist_stack_le (r : RegularPlace v) (p : 0 < a) (h : y.In fun X => On S X) (h' : y'.In fun X => On S X) :
    locDist v a (stack K.gauss y) (stack K.gauss y') ≤ flagDist v a y y' := by
  rw [r.locDist_eq p, r.flagDist_eq p, K.redAt_stack h, K.redAt_stack h']
  exact (factors_redAt v a S).dist_stack_le (fun t => on_redAt (h t)) (fun t => on_redAt (h' t))
    (fun t => ⟨_, ⟨K.neutral_gauss t, On.compl (K.on_gauss t) K.disjoint⟩, rfl⟩) (((isSpec_redMap v a).law _).trans_le K.law_le)

end IndependentSpectators
end GaussianFoundations.Flag

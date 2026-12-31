import AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.PurelyTranscendentalSources
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.NonabelianProPQuotient
import AnabelianGeometry.ProPGrothendieckConjecture.UnramifiedModelStatement

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ IntermediateField
theorem mvN {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} {a b : Fin g → Q} (h : IsProPSurfaceGroup p a b) : ∃ x y : Q, x * y ≠ y * x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.1
  have := grp_heis_finite p
  obtain ⟨t, ⟨-, u, -⟩, -⟩ := h.2.2 _ (grp_heis_pgroup p) (Fin.cons ⟨1, 0, 0⟩ fun _ => ⟨0, 1, 0⟩) 1 (by simp [rel])
  refine ⟨a 0, a 1, fun e => ?_⟩
  have v := congrArg (fun x => (t x).c) e
  simp [show t (a 0) = _ from congrFun u 0, show t (a 1) = _ from congrFun u 1, grp_heis_mul] at v
theorem mvQ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G} (n : N.Normal) (c : IsClosed (N : Set G)) : ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E)
    (_ : IsTopologicalGroup E) (_ : T2Space E) (j : G →* E), Continuous j ∧ Function.Surjective j ∧ j.ker = N :=
  ⟨G ⧸ N, _, _, inferInstance, inferInstance, QuotientGroup.mk' N, continuous_quot_mk, QuotientGroup.mk'_surjective N, QuotientGroup.ker_mk' N⟩
end ProPGrothendieck

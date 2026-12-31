import AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Statement

namespace ProPGrothendieck.MonodromyTensorLemmas
open ProPGrothendieck.MotivicMarkedExtensions.T1
theorem trace_condition_mono {R R' : (_ _ _ : Prop) → Prop} {p : ℕ} [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)}
    (h : ∀ d f a : Prop, (a → d ∧ f) → R d f a → R' d f a) (t : LayerTracesOfCompleteCurves R p j π) : LayerTracesOfCompleteCurves R' p j π := fun O N Δ _ H ϖ η a b c d e => by
  obtain ⟨F, _, _, _, r, C, ρ, S, x, y, z⟩ := t O N Δ H ϖ η a b c d e
  exact ⟨F, _, _, ‹_›, r, C, ρ, S, x, y, h _ _ _ (by rintro rfl; exact ⟨dense_univ, 1, one_ne_zero, fun _ _ _ _ _ _ _ => trivial⟩) z⟩
theorem existsClosedSurfaceExtension_of (km : K.ClosedSurfaceExamples) (nc : MonodromyConditionNecessary) : ExistsClosedSurfaceExtension := fun r hr h => km r hr fun K κ P E _ _ _ _ _ _ _ _ _ _ j π x nf g a b g2 pre e ⟨l, _, gm⟩ => by
  subst e
  refine (Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)).mono (fun p o => ?_) (h K κ P E j π x nf a b pre)
  have : Fact p.Prime := ⟨o.1⟩
  exact ⟨‹_›, nc p g K κ P E j π a b o.2 x g2 pre l gm⟩
end ProPGrothendieck.MonodromyTensorLemmas

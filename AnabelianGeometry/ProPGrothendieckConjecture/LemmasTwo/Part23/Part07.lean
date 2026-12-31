import Mathlib

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Finset Function Topology

@[to_additive fv_shs]
theorem fv_shp {M : Type} [CommMonoid M] {n : ℕ} (g : ℕ → M) (h : g n = g 0) : ∏ i ∈ range n, g (i + 1) = ∏ i ∈ range n, g i := by
  cases n with
  | zero => rfl
  | succ q => rw [prod_range_succ, prod_range_succ' g, h]

variable {p : ℕ} [hp : Fact p.Prime] {X : Type} {T : X → X}
variable [TopologicalSpace X]
variable [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
variable {E : Type} [TopologicalSpace E] [CompactSpace E] {o t : E → X} (p2 : p ≠ 2) (co : Continuous o) (ct : Continuous t)
  (h1 : ∀ f : X → ZMod p, Continuous f → (∀ e, f (t e) = f (o e)) → ∃ s, ∀ v, f v = s)
  (h2 : ∀ h : E → ZMod p, Continuous h → ∃ f : X → ZMod p, Continuous f ∧ ∀ e, f (t e) - f (o e) = h e)
  (c : Continuous T) (hT : ∀ x, T^[p] x = x)
  (ad : ∀ e, ∃ e', (o e' = T (o e) ∧ t e' = T (t e)) ∨ (o e' = T (t e) ∧ t e' = T (o e))) (fr : ∀ e, T (o e) = o e → T (t e) ≠ t e)
include p2 co ct h1 h2 c hT ad fr
end ProPGrothendieck.MotivicMarkedExtensions.W

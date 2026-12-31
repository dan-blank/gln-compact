import ZilberPink.ShimuraEffective.SizeBounds.Defs
import ZilberPink.ShimuraEffective.SizeBounds.SmallAlgebraicNumbers

noncomputable section
namespace ShimuraEffective.K.P
open MvPolynomial Finset SizeClosure Complex
attribute [local irreducible] pw

theorem two {R : ℕ} (b : Big R) {k : ℕ} (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
class CR (α : Type) [FiniteCoordinates₂ ℂ α] [FiniteCoordinates₂ ℝ α] : Prop where
  a : ∀ j b, ∃ j', ∀ x : α, FiniteCoordinates₂.e (K := ℝ) (FiniteCoordinates₂.e (K := ℂ) x j) b = FiniteCoordinates₂.e (K := ℝ) x j'
  b : ∀ j', ∃ j b, ∀ x : α, FiniteCoordinates₂.e (K := ℝ) (FiniteCoordinates₂.e (K := ℂ) x j) b = FiniteCoordinates₂.e (K := ℝ) x j'
section
variable {α β σ τ : Type} [FiniteCoordinates₂ ℂ α] [FiniteCoordinates₂ ℝ α] [u : CR α] [Fintype σ] [Fintype τ] {R : ℕ}
instance : CR ℂ := ⟨fun _ b => ⟨b, fun _ => rfl⟩, fun b => ⟨(), b, fun _ => rfl⟩⟩
instance : CR Unit := ⟨(·.elim), (·.elim)⟩
instance [FiniteCoordinates₂ ℂ β] [FiniteCoordinates₂ ℝ β] [v : CR β] : CR (α × β) := ⟨Sum.rec (fun j b => (u.a j b).elim fun k e => ⟨.inl k, (e ·.1)⟩) fun j b => (v.a j b).elim fun k e => ⟨.inr k, (e ·.2)⟩,
  Sum.rec (fun k => let ⟨j, b, e⟩ := u.b k; ⟨.inl j, b, (e ·.1)⟩) fun k => let ⟨j, b, e⟩ := v.b k; ⟨.inr j, b, (e ·.2)⟩⟩
instance : CR (σ → α) := ⟨fun j b => (u.a j.2 b).elim fun k e => ⟨(j.1, k), fun x => e (x j.1)⟩,
  fun k => let ⟨j, b, e⟩ := u.b k.2; ⟨(k.1, j), b, fun x => e (x k.1)⟩⟩
instance : CR (Matrix σ τ α) := inferInstanceAs (CR (σ → τ → α))
variable (b : Big R) (n' : cd ℂ α ≤ R) (n : cd ℝ α ≤ R)
include b n n'
end
end ShimuraEffective.K.P

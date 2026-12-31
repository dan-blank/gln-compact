import GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Currents.HahnBanachExtension

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function Filter MvPolynomial
open Bundles (Alone fine)

variable [Datum] {ι κ S : Type} [MulAction (ι → Γ) S] {Z : Set (ι → G)} {g : ι → G} {R : ℕ}

variable [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ] {χ : Poly ι →ₗ[ℝ] ℝ}

open scoped Classical

omit [Fintype ι] in
theorem Admissible.restrict {F : (ι → G) → S → ℝ} (h : Admissible F) {p : (ι → G) → S → Prop} [∀ g y, Decidable (p g y)]
    (i : ∀ (γ : ι → Γ) g y, p (γ • g) (γ • y) ↔ p g y) (m : ∀ y, Measurable (p · y)) : Admissible fun g y => if p g y then F g y else 0 :=
  ⟨by simp [i, h.smul], fun y => .ite (m y).setOf (h.measurable y) measurable_const, fun y => (h.bounded y).imp fun C b g => by have := b g; grind⟩

end SteinbergRankThree.Picard.Minors

import Mathlib
namespace ArtinSoluble.R.Divides
open Matrix
variable {A B n ι K K' : Type} [CommRing A] [CommRing B] [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  [Fintype K] [Fintype K'] {a : Matrix ι n A} {b : Matrix K ι A} {c : Matrix K' ι A}

variable (a b c) in
def SplitKer : Prop := ∃ (r : Matrix n ι A) (σ : Matrix ι K A) (τ : Matrix ι K' A), r * a = 1 ∧ a * r + σ * b + τ * c = 1

theorem SplitKer.map (h : SplitKer a b c) (f : A →+* B) : SplitKer (a.map f) (b.map f) (c.map f) := by
  obtain ⟨r, σ, τ, h1, h2⟩ := h
  refine ⟨r.map f, σ.map f, τ.map f, ?_⟩
  simp only [← Matrix.map_mul, ← Matrix.map_add _ (map_add f), h1, h2]
  simp

end ArtinSoluble.R.Divides

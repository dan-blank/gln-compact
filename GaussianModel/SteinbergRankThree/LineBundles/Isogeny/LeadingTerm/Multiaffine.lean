import Mathlib

noncomputable section
namespace SteinbergRankThree.Isogeny.Leading
open Filter Topology fwdDiff

variable {M κ G : Type*} [AddCommMonoid M] {d e : M → ℝ} {x y p q : M}

@[simp] def mixed : List M → (M → ℝ) → ℝ
  | [], d => d 0
  | x :: l, d => mixed l (Δ_[x] d)

theorem mixed_map {N : Type*} [AddCommMonoid N] (f : N →+ M) (l : List N) (d : M → ℝ) : mixed (l.map f) d = mixed l (d <| f ·) := by
  induction l generalizing d with
  | nil => simp
  | cons k l i => exact (i _).trans (congrArg _ (funext fun _ => by simp [fwdDiff]))

variable [CommGroup G]

def determinant (y : Fin 2 → Fin 2 → G) (B : G → G → ℝ) : ℝ :=
  let polar (a b) (f : G → ℝ) := f (y 0 a * y 1 b) - f (y 0 a) - f (y 1 b)
  polar 0 0 (polar 1 1 <| B ·) - polar 0 1 (polar 1 0 <| B ·)

end SteinbergRankThree.Isogeny.Leading

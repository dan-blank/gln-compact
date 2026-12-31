import Mathlib

noncomputable section
namespace AutomorphicGLn.Converse.Error
open Metric Filter Topology ComplexConjugate Set
open Complex (I)
open Real (exp)

variable {f g u : ℂ → ℂ} {c s : ℂ} {r t B H H' M : ℝ} {Z : Multiset ℂ}

structure Near (r H t : ℝ) (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f (closedBall (2 + t * I) (3 / 2 + 4 * r))
  bound : ∀ s ∈ closedBall (2 + t * I) (3 / 2 + 4 * r), ‖f s‖ ≤ exp H
  centre : 1 ≤ exp H * ‖f (2 + t * I)‖
  symm (s : ℂ) : |s.re - 1 / 2| < 4 * r → analyticOrderAt f (1 - conj s) = analyticOrderAt f s

theorem Near.mono (h : Near r H t f) (l : H ≤ H') : Near r H' t f :=
  { h with bound := fun s hs => (h.bound s hs).trans (by gcongr), centre := h.centre.trans (by gcongr) }

structure Split (r B t : ℝ) (f : ℂ → ℂ) (Z : Multiset ℂ) (u : ℂ → ℂ) : Prop where
  card : Z.card ≤ B
  symm : Z.map (1 - conj ·) = Z
  rest : ∀ s ∈ closedBall (1 / 2 + t * I) r, DifferentiableAt ℂ u s ∧ ‖u s‖ ≤ B
  lower : ∀ s ∈ closedBall (1 / 2 + t * I) r, (Z.map (‖s - ·‖)).prod ≤ exp B * ‖f s‖
  eq : ∀ s ∈ closedBall (1 / 2 + t * I) r, f s ≠ 0 → logDeriv f s = (Z.map fun ρ => (s - ρ)⁻¹).sum + u s

theorem norm_prod_sub (Z : Multiset ℂ) (s : ℂ) : ‖(Z.map (s - ·)).prod‖ = (Z.map (‖s - ·‖)).prod := by
  induction Z using Multiset.induction <;> simp [*]

theorem prod_norm_nonneg (Z : Multiset ℂ) (s : ℂ) : 0 ≤ (Z.map (‖s - ·‖)).prod := norm_prod_sub Z s ▸ norm_nonneg _

namespace Split
variable (h : Split r B t f Z u)
include h

theorem ne_zero (hs : s ∈ closedBall (1 / 2 + t * I) r) (ne : (Z.map (‖s - ·‖)).prod ≠ 0) : f s ≠ 0 :=
  fun e => ne (le_antisymm (by simpa [e] using h.lower s hs) (prod_norm_nonneg _ _))

end Split

end AutomorphicGLn.Converse.Error

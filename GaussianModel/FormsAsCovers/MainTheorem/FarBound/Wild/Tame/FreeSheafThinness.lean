import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.ApproximateCommutation
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.DefectRanks
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.FineSheafApproximation

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Tame

open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational Finset Transport Transport.Frame Robustness.Ranks Robustness.Hodge
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open FormsAsCovers.Language.Thick (coh)

variable {P : Type} [Divisors P] {d k : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {u : Deg H} {r : ℝ}

theorem add_pow_le_linear {x y θ : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (m : θ ∈ Set.Icc 0 1) (d : ℕ) : (x + θ * y) ^ d - x ^ d ≤ θ * (x + y) ^ d := by
  have := (convexOn_pow d).2 p (add_nonneg p q) (sub_nonneg.2 m.2) m.1 (sub_add_cancel ..)
  rw [show (1 - θ) • x + θ • (x + y) = x + θ * y by simp; ring] at this
  simp only [smul_eq_mul] at this; linarith [mul_nonneg m.1 (pow_nonneg p d)]

end FormsAsCovers.Summit.Far.Tame

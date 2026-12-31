import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.ReadingRows
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.GridCoordinates

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Strong
open GaussianFoundations.Laurent QuaternionForms Filter Topology Products
open Products.Lat (Dir Point)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P ι τ : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F}
  {S : Products.Generic.Site W} {Z : W.Sub} {rows : τ → Point} {n : ι}

open Prime.Interior in
theorem Course.twists_eq (R : Course S Z rows) {c h w : Prime.Interior.rows F} {r₀ : ℕ} (flat : twoFactorBound c = 0 ∧ twoFactorBound h = 0 ∧ tiny w = 0)
    (start : R.o = point (c + r₀ • (h + w)) ∧ R.e₀.1 = (tiny (c + r₀ • (h + w))).1) (step : R.p = point h ∧ R.q = point (h + w) ∧ R.e.1 = (tiny h).1) (n) (r : ℕ) :
    value n h = R.step n ∧ value n (c + (r₀ + r) • (h + w)) - (r₀ + r) • twoFactorBound w = R.start n + r • R.stride n ∧
      R.start n + r • R.stride n + (r₀ + r) • twoFactorBound w = r • value n (h + w) + value n (c + r₀ • (h + w)) := by
  have e₀ : R.start n = degree F n (point (c + r₀ • (h + w))) + Prime.Interior.term n (tiny (c + r₀ • (h + w))) := congrArg₂ (F.deg · n + · n) start.1 start.2
  have e₁ : R.step n = degree F n (point h) + Prime.Interior.term n (tiny h) := congrArg₂ (F.deg · n + · n) step.1 step.2.2
  have e₂ : R.stride n = degree F n (point (h + w)) + Prime.Interior.term n (tiny h) := congrArg₂ (F.deg · n + · n) step.2.1 step.2.2
  rw [e₀, e₁, e₂]; simp only [value_eq, map_add, map_nsmul, flat, map_zero]; and_intros <;> module

end FormsAsCovers.Summit.Strong

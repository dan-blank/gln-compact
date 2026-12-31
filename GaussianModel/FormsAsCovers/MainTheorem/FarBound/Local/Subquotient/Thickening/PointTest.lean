import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.PolynomialTests
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PointTest
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.LongLineRows

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Scales.Point
open CategoryTheory RamanujanBound Filter Transport
open Grand.Limit (Divisors IsConvex)
open Fibres (polars)

variable {P P₀ ι R : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀}
  [Ring R] [Algebra ℚ R] [BigLength R] {H : (convex P).Convex} {b : Band P} (k : List (LinePolynomialData d b)) (x : Point b)

def error : Point b → ℝ | finite .. => 0 | ball (w := w) (l := l) .. => b.error k.length w l

def IsClose (H : (convex P).Convex) : Prop :=
  Always d H b.U {x.inner k} fun h χ m => ∀ N ≥ (1 : ℝ), IsConvex (h - N • b.Z) → N ^ k.length * |x.test k H χ - global k H χ| ≤ x.error k * m

theorem eventually_isClose : ∀ᶠ H in polars P, x.IsClose k H := by
  obtain _ | ⟨C, β, good, holds⟩ := x
  · exact .of_forall fun H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp [test, error]
  exact eventually_inner k good holds

variable {k x} (w : x.Works R X.self.all H k)
include w

end FormsAsCovers.Summit.Far.Scales.Point

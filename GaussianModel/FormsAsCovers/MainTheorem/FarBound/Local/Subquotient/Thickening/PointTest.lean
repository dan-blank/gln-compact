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

theorem Works.close (near : x.IsClose k H) {T : Diagonal.PartialClassEmbedding.Test (X.self.all.axes H)} {π} {M ε B N : ℝ} (c : Computes T ((N ^ k.length / M) • π ⌈N⌉₊))
    (a : Approximates k π M ε B id H) (pos : 0 < M) (one : 1 ≤ B) (late : 2 * B ≤ N) (u : IsConvex (H.1 - b.U)) (z : IsConvex (H.1 - N • b.Z)) {E : (X.self.all.axes H).Mod R}
    (thick : IsThickOnMajorant E) (core : Lies x.core E) (inside : Lies (x.inner k) E) :
    |N ^ k.length / M * x.value k E - Diagonal.PartialClassEmbedding.value T.t E| ≤ (x.error k + ε) / M * size ((convex P).polar H) E := by
  obtain ⟨i⟩ := Lift.ripe_iso_of_isThickOnMajorant thick
  have N0 : 0 < N := by linarith
  have first := near Robustness.ExactTestTheory.ample_polar u thick (by simpa) N (by linarith) z
  rw [w.inner core inside, show (Lift.partAlongDirection E).obj.chi = E.obj.chi from funext fun a => TriAdditive.iso (Axes.chi_additive _ _ a) i, c.value, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    ← mul_sub, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div]
  grw [abs_sub_le _ (global k H E.obj.chi), mul_add, first, a.le one Robustness.ExactTestTheory.ample_polar u late z thick]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Far.Scales.Point

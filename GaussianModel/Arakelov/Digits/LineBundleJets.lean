import GaussianModel.Arakelov.Digits.NarrowBundles
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Arakelov.Digit
open Finset Filter Topology Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
open MvPowerSeries (C monomial)
variable {R I : Type} [CommRing R] {d : ℕ} {u : I → ℕ}

theorem Admits.range {t : I → ℕ} {f : I → ℕ → Series d R} (s : Short u t) (h : Admits (I := Σ i, Fin (t i)) (u ·.1) fun p => f p.1 p.2) : Admits u fun i => ∑ j ∈ range (t i), f i j :=
  have : CardHasFewDigits u (Fin <| t ·) := ⟨by simpa using s.hasFewDigits_of_short⟩
  (Admits.sum (f := fun i (j : Fin (t i)) => f i j) h).congr fun _ => (sum_range _).symm

end Arakelov.Digit

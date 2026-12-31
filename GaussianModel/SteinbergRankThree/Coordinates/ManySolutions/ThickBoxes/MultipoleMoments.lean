import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Defs
import Mathlib.RingTheory.ReesAlgebra

namespace SteinbergRankThree.Coordinates.Many.Thick
open Finset
open Fintype (card)

variable {R S P : Type} [CommRing R]

open MvPowerSeries

theorem Splits.mono {γ κ ι : Type} {A : S → Matrix κ ι R} {cl : S → γ} {I M M'} (h : Splits A cl I M) (l : M ≤ M') : Splits A cl I M' :=
  let ⟨a, b, c, d, e, f, g⟩ := h; ⟨a, b, c, d, e, f.trans l, g⟩

end SteinbergRankThree.Coordinates.Many.Thick

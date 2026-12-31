import AnabelianGeometry.Foundations.MagnusExpansion.SurfaceRelator
import AnabelianGeometry.Foundations.MagnusExpansion.RankTwoAdaptedLetters

namespace PadicSections
namespace MagnusFiltration
namespace NormalWordSpanning

open Classical WordCoefficientFiltration FirstLetterOperator NilpotentLetterRelator

variable (g n : ℕ)

theorem hg1 : 1 ≤ g + 1 := Nat.le_add_left 1 g

theorem fin0 : (⟨0, hg1 g⟩ : Fin (g + 1)) = 0 := rfl

theorem normal_tail {a : SL (g + 1)} {e : List (SL (g + 1))} (h : SNormal (hg1 g) (a :: e)) :
    SNormal (hg1 g) e := by
  cases e with
  | nil => trivial
  | cons b e => exact h.2

variable {g}

variable (g)

variable {g}

variable (p w : ℕ)

end NormalWordSpanning
end MagnusFiltration
end PadicSections

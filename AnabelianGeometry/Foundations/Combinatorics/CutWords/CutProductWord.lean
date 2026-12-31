import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Defs
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity
import AnabelianGeometry.Foundations.Valuations.NewtonBounds.Defs

noncomputable section

namespace PadicSections
namespace G
namespace CutProductWord

theorem foldl_mul {M : Type} [Monoid M] {n : ℕ} (f : Fin n → M) :
    ∀ (l : List (Fin n)) (P ep : M), l.foldl (fun P i => f i * P) (P * ep) =
      l.foldl (fun P i => f i * P) P * ep := by
  intro l
  induction l with
  | nil => intro P ep; rfl
  | cons i l ih =>
    intro P ep
    simp only [List.foldl_cons]
    rw [← mul_assoc, ih]

end CutProductWord
end G
end PadicSections

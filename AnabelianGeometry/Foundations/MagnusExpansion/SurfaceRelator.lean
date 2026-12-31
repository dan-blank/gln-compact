import AnabelianGeometry.Foundations.MagnusExpansion.LetterOperator

namespace PadicSections
namespace MagnusFiltration
namespace NilpotentLetterRelator

open Classical WordCoefficientFiltration FirstLetterOperator

theorem truncatedInvOneAdd_inv {A : Type} [Ring A] (n : ℕ) {x : A} (hx : x ^ n = 0) :
    (1 + x) * truncatedInvOneAdd n x = 1 ∧ truncatedInvOneAdd n x * (1 + x) = 1 := by
  have h0 : (-x) ^ n = 0 := by rw [neg_pow, hx, mul_zero]
  constructor
  · have := mul_neg_geom_sum (-x) n
    rw [sub_neg_eq_add, h0, sub_zero] at this
    exact this
  · have := geom_sum_mul_neg (-x) n
    rw [sub_neg_eq_add, h0, sub_zero] at this
    exact this

def uu {A : Type} [Ring A] (n : ℕ) (x : A) (hx : x ^ n = 0) : Aˣ :=
  ⟨1 + x, truncatedInvOneAdd n x, (truncatedInvOneAdd_inv n hx).1, (truncatedInvOneAdd_inv n hx).2⟩

end NilpotentLetterRelator
end MagnusFiltration
end PadicSections

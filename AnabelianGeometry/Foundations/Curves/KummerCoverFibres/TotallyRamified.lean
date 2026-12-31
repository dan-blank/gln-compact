import Mathlib
import AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Divisors
import AnabelianGeometry.Foundations.FunctionFields.KummerCover.UniformizerValue

namespace PadicSections
namespace G

open PadicSections.B

theorem false_of_mul_prime_eq_one_or_neg_one {l : ℕ} (hl : l.Prime) {s : ℤ} (hs : s = 1 ∨ s = -1) {n : ℤ}
    (h : n * l = s) : False := by
  have hd : (l : ℤ) ∣ 1 := by
    rcases hs with rfl | rfl
    · exact ⟨n, by rw [← h]; ring⟩
    · exact ⟨-n, by linear_combination h⟩
  have := Int.eq_one_of_dvd_one (by positivity) hd
  exact hl.one_lt.ne' (by exact_mod_cast this)

variable {k F F₁ : Type} [Field k] [Field F] [Field F₁] [Algebra k F] [Algebra F F₁] [Algebra k F₁]

end G
end PadicSections

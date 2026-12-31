import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Curves.KummerCoverFibres.TotallyRamified

namespace PadicSections
namespace G

open PadicSections.B

variable {k F F₁ : Type} [Field k] [Field F] [Field F₁] [Algebra k F] [Algebra F F₁] [Algebra k F₁]
  [IsScalarTower k F F₁]

theorem pow_ne_of_reduced_divisor (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdiv : ∀ x : F, x ≠ 0 → ∃ D : HDiv k F, IsDivOf k F x D) {l : ℕ} (hl : l.Prime) {f : F}
    {E : HDiv k F} (hE : IsDivOf k F f E) (hred : IsReducedDivisor E) (hE0 : E ≠ 0) :
    ∀ b : F, b ^ l ≠ f := by
  intro b hb
  obtain ⟨V, hV⟩ : ∃ V, E V ≠ 0 := by
    by_contra h; push Not at h; exact hE0 (Finsupp.ext h)
  obtain ⟨t, ht⟩ := hu V
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne_zero] at hb
    have h := hE V t ht
    rw [← hb, map_zero] at h
    exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) h.symm
  obtain ⟨Db, hDb⟩ := hdiv b hb0
  have h := hE V t ht
  rw [← hb, map_pow, hDb V t ht, ← zpow_natCast, ← zpow_mul] at h
  have h2 := valuation_unif_zpow_inj₂ ht h
  have hs : E V = 1 ∨ E V = -1 := by
    rcases hred V with h3 | h3 | h3
    · exact Or.inr h3
    · exact absurd h3 hV
    · exact Or.inl h3
  exact false_of_mul_prime_eq_one_or_neg_one hl hs h2

end G
end PadicSections

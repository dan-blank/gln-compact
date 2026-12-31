import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Defs

namespace PadicSections
namespace G

variable {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

theorem valuation_eq_one_of_pow_eq_one₆ {W : ValuationSubring A} (a : A) (ha : a ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    (h : W.valuation a ^ m = 1) : W.valuation a = 1 := by
  have h0 : W.valuation a ≠ 0 := by simpa using ha
  rcases lt_trichotomy (W.valuation a) 1 with hl | he | hg
  · exfalso
    have : W.valuation a ^ m < 1 := pow_lt_one₀ zero_le' hl (by omega)
    rw [h] at this
    exact lt_irrefl _ this
  · exact he
  · exfalso
    have : 1 < W.valuation a ^ m := one_lt_pow₀ hg (by omega)
    rw [h] at this
    exact lt_irrefl _ this

theorem valuation_eq_one_of_isFrobeniusPeriodicConstant {W : ValuationSubring A} (a : A) (ha : a ≠ 0) (hc : IsFrobeniusPeriodicConstant p A a)
    (hp : 1 < p) : W.valuation a = 1 := by
  obtain ⟨n, hn, he⟩ := hc
  have hpn : 1 < p ^ n := Nat.one_lt_pow (by omega) hp
  have h0 : W.valuation a ≠ 0 := by simpa using ha
  apply valuation_eq_one_of_pow_eq_one₆ a ha (p ^ n - 1) (by omega)
  have h2 : W.valuation a ^ (p ^ n - 1) * W.valuation a = 1 * W.valuation a := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), ← map_pow, he, one_mul]
  exact mul_right_cancel₀ h0 h2

end G
end PadicSections

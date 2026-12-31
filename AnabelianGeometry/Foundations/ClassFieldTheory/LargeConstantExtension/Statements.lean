import Mathlib
import AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.Statements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem dvd_card_pow_totient_mul_sub_one (p : ℕ) (hp : p.Prime) (ka : Type) [Field ka] [Finite ka] [CharP ka p]
    (n : ℕ) (hn : 0 < n) (hpn : ¬ p ∣ n) (m : ℕ) :
    n ∣ Nat.card ka ^ (n.totient * m) - 1 := by
  have : Fintype ka := Fintype.ofFinite ka
  obtain ⟨k, -, hk⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (k : ℕ) := by rw [Nat.card_eq_fintype_card, hk]
  have hcop : Nat.Coprime (Nat.card ka) n := by
    rw [hq]; exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn)
  have h1 : Nat.card ka ^ (n.totient * m) ≡ 1 [MOD n] := by
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_totient hcop).pow m
  have hpos : 1 ≤ Nat.card ka ^ (n.totient * m) :=
    Nat.one_le_pow _ _ (Nat.card_pos)
  exact (Nat.modEq_iff_dvd' hpos).1 h1.symm

end FunctionFieldLFunctionRoots
end G
end PadicSections

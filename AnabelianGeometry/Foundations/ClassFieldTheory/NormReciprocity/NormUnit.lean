import AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.IdeleCharacter
import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.GeometricCurve

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem charP_of_card_eq_prime_pow₂ {ka k : Type} [Field ka] [Finite ka] [Field k] [Algebra ka k] (p f : ℕ) (hp : p.Prime)
    (hc : Nat.card ka = p ^ f) : CharP k p := by
  have : Fintype ka := Fintype.ofFinite ka
  obtain ⟨n, hq, hn⟩ := FiniteField.card ka (ringChar ka)
  have hf : f ≠ 0 := by
    rintro rfl
    rw [pow_zero, Nat.card_eq_fintype_card] at hc
    exact absurd hc (Fintype.one_lt_card (α := ka)).ne'
  rw [Nat.card_eq_fintype_card, hn] at hc
  obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (PNat.ne_zero n)
  rw [hn'] at hc
  have hpq := (Nat.Prime.pow_inj hq hp hc).1
  have : CharP ka p := hpq ▸ ringChar.charP ka
  exact charP_of_injective_algebraMap (algebraMap ka k).injective p

end FunctionFieldLFunctionRoots₂
end G
end PadicSections

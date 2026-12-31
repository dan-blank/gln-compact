import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace CyclotomicRootsField

open Polynomial

theorem ext {F k C : Type} [Field F] [Field k] [Field C] [IsAlgClosed C] (p : ℕ) (hp : p.Prime)
    (hk : ∀ y : k, ∃ n : ℕ, 1 ≤ n ∧ y ^ (p ^ n) = y) (φ : F →+* k) (ψ0 : F →+* C) :
    ∃ ψ : k →+* C, ∀ x, ψ (φ x) = ψ0 x := by
  letI : Algebra F k := φ.toAlgebra
  letI : Algebra F C := ψ0.toAlgebra
  haveI : Algebra.IsAlgebraic F k := by
    refine ⟨fun y => ?_⟩
    obtain ⟨n, hn, h⟩ := hk y
    have h1 : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
    refine ⟨X ^ (p ^ n) - X, FiniteField.X_pow_card_sub_X_ne_zero F h1, ?_⟩
    simp [h]
  let f : k →ₐ[F] C := IsAlgClosed.lift
  exact ⟨f.toRingHom, fun x => f.commutes x⟩

end CyclotomicRootsField
end G
end PadicSections

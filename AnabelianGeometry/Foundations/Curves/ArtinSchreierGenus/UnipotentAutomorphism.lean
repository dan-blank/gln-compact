import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.AutomorphismFixedField

variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem nil {p : ℕ} [Fact p.Prime] [CharP F p] (γ : L ≃ₐ[F] L) (hγ : ∀ y, (γ ^ p) y = y) (y : L) :
    ((γ.toLinearMap - 1) ^ p) y = 0 := by
  have : CharP (L →ₗ[F] L) p :=
    Module.charP_end ⟨1, (Ideal.torsionOf_eq_bot_iff_of_noZeroSMulDivisors (M := L) (R := F) (1 : L)).2 one_ne_zero⟩
  rw [sub_pow_char_of_commute p (Commute.one_right _), one_pow]
  have hpow : ∀ q : ℕ, ∀ x : L, (γ.toLinearMap ^ q) x = (γ ^ q) x := by
    intro q
    induction q with
    | zero => intro x; simp
    | succ q ih => intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, AlgEquiv.mul_apply, ih]; rfl
  rw [LinearMap.sub_apply, hpow, hγ, Module.End.one_apply, sub_self]

end PadicSections.G.AutomorphismFixedField

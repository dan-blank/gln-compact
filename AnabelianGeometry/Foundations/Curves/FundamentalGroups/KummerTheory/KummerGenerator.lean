import Mathlib

noncomputable section

namespace PadicSections
namespace K
namespace KummerGeneratorOfCharacter

variable {F : Type} [Field F]

def chi (n : ℕ) [NeZero n] (u : Fˣ) (hu : u ^ n = 1) : Multiplicative (ZMod n) →* Fˣ where
  toFun a := u ^ (Multiplicative.toAdd a).val
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul]
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.mod_add_div ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) n]
    rw [pow_add, pow_mul, hu, one_pow, mul_one]

variable {M : Type} [Field M] [Algebra F M]

theorem pow_mem [IsGalois F M] (n : ℕ) (ζ : F) (hζ : ζ ^ n = 1) (e : (M ≃ₐ[F] M) → ℕ) (w : M)
    (hw : ∀ σ : M ≃ₐ[F] M, σ w = algebraMap F M (ζ ^ e σ) * w) :
    ∃ h : F, w ^ n = algebraMap F M h := by
  obtain ⟨h, hh⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (w ^ n)).2 fun σ => by
    rw [map_pow, hw σ, mul_pow, ← map_pow, ← pow_mul, mul_comm (e σ), pow_mul, hζ, one_pow,
      map_one, one_mul]
  exact ⟨h, hh.symm⟩

end KummerGeneratorOfCharacter
end K
end PadicSections

end

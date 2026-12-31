import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleRootSequence

variable {T : Type} [Field T] {l : ℕ}

theorem step (hl : 0 < l) (ζ : ℕ → T) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (l ^ m))
    (hζs : ∀ m, ζ (m + 1) ^ l = ζ m) (F : T) (hF : F ≠ 0) (m : ℕ) (s : T)
    (hs : s ^ (l ^ m) = F) (y : T) (hy : y ^ (l ^ (m + 1)) = F) :
    ∃ s' : T, s' ^ l = s ∧ s' ^ (l ^ (m + 1)) = F := by
  have hy0 : y ≠ 0 := fun h => hF (by rw [← hy, h, zero_pow (pow_ne_zero _ hl.ne')])
  have hs0 : s ≠ 0 := fun h => hF (by rw [← hs, h, zero_pow (pow_ne_zero _ hl.ne')])
  have h1 : (y ^ l / s) ^ (l ^ m) = 1 := by
    rw [div_pow, ← pow_mul, ← pow_succ', hy, hs, div_self hF]
  haveI : NeZero (l ^ m) := ⟨pow_ne_zero _ hl.ne'⟩
  obtain ⟨i, -, hi⟩ := (hζ m).eq_pow_of_pow_eq_one h1
  have hsl : (y / ζ (m + 1) ^ i) ^ l = s := by
    rw [div_pow, ← pow_mul, mul_comm i l, pow_mul, hζs, hi,
      div_div_cancel₀ (pow_ne_zero _ hy0)]
  refine ⟨y / ζ (m + 1) ^ i, hsl, ?_⟩
  rw [pow_succ', pow_mul, hsl, hs]

end CompatibleRootSequence
end G
end PadicSections

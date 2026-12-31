import Mathlib
import AnabelianGeometry.Foundations.LocalFields.CyclotomicIntegers.FrobeniusFixed
import AnabelianGeometry.Foundations.LocalFields.CyclotomicIntegers.PrimitiveRootGenerator

noncomputable section

namespace PadicSections
namespace G
namespace CyclotomicIntegersUniformizer

open VirtualEigenvalueFunctions₂ CyclotomicIntegersNorm CyclotomicIntegersUnits CyclotomicIntegersLocal CyclotomicIntegersFinite CyclotomicUniformizerCandidate CyclotomicFrobeniusFixed

variable (l : ℕ) [Fact l.Prime]

theorem dvd_of_fix {N q : ℕ} (hN : 1 ≤ N) (hq : 2 ≤ q) {p : PadicAlgCl l}
    (hfix : ∀ x ∈ PadicCyclotomicIntegers l N, Dvd l N p (x ^ q - x)) {x : PadicAlgCl l} (hx : x ∈ PadicCyclotomicIntegers l N)
    (hlt : ‖x‖ < 1) : Dvd l N p x := by
  obtain ⟨y, hy, e⟩ := hfix x hx
  set u := x ^ (q - 1) - 1 with hu
  have huO : u ∈ PadicCyclotomicIntegers l N := Subring.sub_mem _ (Subring.pow_mem _ hx _) (Subring.one_mem _)
  have hpow : ‖x ^ (q - 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt (by omega)
  have hu1 : ‖u‖ = 1 := by
    apply le_antisymm (norm_le_one l hN huO)
    have h := PadicAlgCl.isNonarchimedean l (x ^ (q - 1)) (-u)
    rw [hu, neg_sub, add_sub_cancel, norm_one, norm_sub_rev] at h
    rcases le_max_iff.1 h with h' | h'
    · exact absurd h' (not_le.2 hpow)
    · exact h'
  have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu1; exact zero_ne_one hu1
  have hxu : x ^ q - x = x * u := by
    rw [hu, mul_sub, mul_one, ← pow_succ']; congr 2; omega
  refine ⟨y * u⁻¹, Subring.mul_mem _ hy (inv_mem l hN huO hu1), ?_⟩
  rw [hxu] at e
  calc x = x * u * u⁻¹ := by field_simp
    _ = p * (y * u⁻¹) := by rw [e]; ring

end CyclotomicIntegersUniformizer
end G
end PadicSections

import Mathlib
import AnabelianGeometry.Foundations.Statements.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

section Int

variable {K M : Type} [Field K] [Field M] [Algebra K M]

theorem mem_valuationSubring_of_isIntegral_base₂ (W : ValuationSubring M) (hK : ∀ c : K, algebraMap K M c ∈ W) (x : M)
    (hx : IsIntegral K x) : x ∈ W := by
  rw [← W.valuation_le_one_iff]
  obtain ⟨f, hm, hf⟩ := hx
  by_cases hn : f.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    have hc : c = 1 := by simpa [Polynomial.Monic, Polynomial.leadingCoeff_C] using hm
    subst hc
    simp at hf
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul, add_eq_zero_iff_eq_neg] at hf
  apply_fun W.valuation at hf
  simp only [Valuation.map_neg, map_pow] at hf
  contrapose! hf
  refine ne_of_lt (W.valuation.map_sum_lt ?_ ?_)
  · simp [hn, (hf.trans' (zero_lt_one)).ne']
  · simp only [Finset.mem_range, map_mul, map_pow]
    intro _ hi
    exact mul_lt_of_le_one_of_lt ((W.valuation_le_one_iff _).2 (hK _)) <| pow_lt_pow_right₀ hf hi

theorem valuationSubring_comap_ne_top_of_isAlgebraic₃ [Algebra.IsAlgebraic K M] (W : ValuationSubring M) (hW : W ≠ ⊤) :
    W.comap (algebraMap K M) ≠ ⊤ := by
  intro h
  apply hW
  refine eq_top_iff.2 fun x _ => mem_valuationSubring_of_isIntegral_base₂ W (fun c => ?_) x
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  have : c ∈ W.comap (algebraMap K M) := by rw [h]; trivial
  exact this

end Int

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

end G
end PadicSections

end

import AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies
import AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Recursion

open Complex MvPolynomial

namespace MumfordTateTateForms
variable {K : IntermediateField ℚ ℂ} {A σ : Type} [Fintype σ] [DecidableEq σ]

theorem partialDeriv_const_eq_zero (k : σ) (c : ℂ) : partialDerivAt k (fun _ : σ → ℂ => c) = fun _ => 0 := by
  funext z; simp [partialDerivAt]

theorem foldr_partialDeriv_const (c : ℂ) :
    ∀ l : List σ, l.foldr partialDerivAt (fun _ : σ → ℂ => c) = fun _ => if l = [] then c else 0
  | [] => by simp
  | k :: l => by
    rw [List.foldr_cons, foldr_partialDeriv_const c l, partialDeriv_const_eq_zero]
    simp

theorem taylorSeries_const₂ (c : ℂ) : tc (fun _ : σ → ℂ => c) = MvPowerSeries.C c := by
  ext d
  rw [coeff_taylorSeries_apply, foldr_partialDeriv_const, MvPowerSeries.coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · have : d.toMultiset.toList ≠ [] := by
      intro hl; rw [Multiset.toList_eq_nil] at hl
      obtain ⟨k, hk⟩ : ∃ k, d k ≠ 0 := by
        by_contra hc; push_neg at hc; exact hd (Finsupp.ext hc)
      have hm : k ∈ d.toMultiset := (Finsupp.mem_toMultiset d k).2 (Finsupp.mem_support_iff.2 hk)
      rw [hl] at hm; simp at hm
    simp [hd, this]

end MumfordTateTateForms

import Mathlib
import AnabelianGeometry.Foundations.Curves.Valuations.DiscretePlaces.OrderedGroupCosets
import AnabelianGeometry.Foundations.Curves.Valuations.DiscretePlaces.RationalFunctionValues

noncomputable section

universe u

namespace PadicSections
namespace V

open B

variable {L FL : Type u} [Field L] [Field FL] [Algebra L FL]

theorem degreeOnePlace_indep (P : HPlace L FL) {t : FL} (ht0 : t ≠ 0) (ht1 : P.1.valuation t < 1)
    {r : ℕ} (f : Fin r → FL) (hf0 : ∀ i, f i ≠ 0)
    (hcos : ∀ i j, i ≠ j → ∀ k : ℤ,
      P.1.valuation (f i) ≠ P.1.valuation (f j) * P.1.valuation t ^ k) :
    LinearIndependent (IntermediateField.adjoin L ({t} : Set FL)) f := by
  classical
  have hγ0 : P.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  let s' := s.filter (fun j => g j ≠ 0)
  have hs'ne : s'.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  obtain ⟨j0, hj0, hmax⟩ := s'.exists_max_image (fun j => P.1.valuation ((g j : FL) * f j)) hs'ne
  have hgv : ∀ j ∈ s', ∃ k : ℤ, P.1.valuation (g j : FL) = P.1.valuation t ^ k := fun j hj =>
    degreeOnePlaceValue_adjoin P ht0 ht1 (g j).2 (fun h => (Finset.mem_filter.1 hj).2 (Subtype.ext h))
  have hdist : ∀ j ∈ s' \ {j0}, P.1.valuation ((g j : FL) * f j) <
      P.1.valuation ((g j0 : FL) * f j0) := by
    intro j hj
    obtain ⟨hjs, hjne⟩ := Finset.mem_sdiff.1 hj
    have hne : j ≠ j0 := fun h => hjne (Finset.mem_singleton.2 h)
    refine lt_of_le_of_ne (hmax j hjs) (fun heq => ?_)
    obtain ⟨a, ha⟩ := hgv j hjs
    obtain ⟨b, hb⟩ := hgv j0 hj0
    apply hcos j0 j (Ne.symm hne) (a - b)
    rw [map_mul, map_mul, ha, hb] at heq
    rw [zpow_sub₀ hγ0, ← mul_div_assoc, eq_div_iff (zpow_ne_zero _ hγ0),
      mul_comm (P.1.valuation (f j0)), mul_comm (P.1.valuation (f j))]
    exact heq.symm
  have hsum' : ∑ j ∈ s', (g j : FL) * f j = 0 := by
    rw [Finset.sum_filter_of_ne]
    · rw [← hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def]
      rfl
    · intro j _ hj h0
      apply hj
      rw [h0, ZeroMemClass.coe_zero, zero_mul]
  have hv := Valuation.map_sum_eq_of_lt P.1.valuation hj0 hdist
  rw [hsum', map_zero] at hv
  have hg0 : (g j0 : FL) ≠ 0 := fun h => (Finset.mem_filter.1 hj0).2 (Subtype.ext h)
  exact (Valuation.ne_zero_iff _).2 (mul_ne_zero hg0 (hf0 j0)) hv.symm

end V
end PadicSections

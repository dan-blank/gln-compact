import ForMathlib.Polynomial.Derivative.Bivariate
import ForMathlib.Elimination.Ideal.Cramer
import ForMathlib.Elimination.Polynomial.Factor
import ForMathlib.Polynomial.Homogeneous.Direction

open MvPolynomial Set

namespace Size

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : GrowthScale} {s g g' : ℕ}

def IsSmallFamily (σ : GrowthScale) (s : ℕ) (S : Set k) (W : Set K) : Prop :=
  ∃ B : Set K, AlgebraicIndepOn k id B ∧ (B ∪ W).Finite ∧ (B ∪ W).ncard ≤ σ.dim s ∧
    W ⊆ smallRoots (σ s) (algebraMap k K '' S ∪ B)

variable {S S' : Set k} {W Y : Set K} {a : K}

theorem IsSmallFamily.of_algebraicIndepOn_of_subset {B : Set K} (indep : AlgebraicIndepOn k id B)
    (subset : B ⊆ W) (finite : W.Finite) (card : W.ncard ≤ σ.dim s)
    (small : W ⊆ smallRoots (σ s) (algebraMap k K '' S ∪ B)) : IsSmallFamily σ s S W := by
  refine ⟨B, indep, ?_⟩
  rw [union_eq_right.2 subset]
  exact ⟨finite, card, small⟩

theorem IsSmallFamily.finite (h : IsSmallFamily σ s S W) : W.Finite := by
  obtain ⟨B, -, finite, -, -⟩ := h
  exact finite.subset subset_union_right

theorem IsSmallFamily.ncard_le (h : IsSmallFamily σ s S W) : W.ncard ≤ σ.dim s := by
  obtain ⟨B, -, finite, card, -⟩ := h
  exact (ncard_le_ncard subset_union_right finite).trans card

theorem IsSmallFamily.card_le (h : IsSmallFamily σ s S W) {ι : Type*} [Fintype ι] {u : ι → K}
    (hu : Function.Injective u) (subset : range u ⊆ W) : Fintype.card ι ≤ σ.dim s := by
  rw [Fintype.card_eq_nat_card, ← ncard_range_of_injective hu]
  exact (ncard_le_ncard subset h.finite).trans h.ncard_le

theorem IsSmallFamily.exists_parameters (h : IsSmallFamily σ s S W) :
    ∃ (B : Set K) (_ : Fintype B), AlgebraicIndependent k ((↑) : B → K) ∧
      Fintype.card B ≤ σ.dim s ∧ W ⊆ smallRoots (σ s)
      (algebraMap k K '' S ∪ range ((↑) : B → K)) := by
  obtain ⟨B, indep, finite, card, small⟩ := h
  refine ⟨B, (finite.subset subset_union_left).fintype, indep, ?_, by rwa [Subtype.range_coe]⟩
  rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  exact (ncard_le_ncard subset_union_left finite).trans card

end Size

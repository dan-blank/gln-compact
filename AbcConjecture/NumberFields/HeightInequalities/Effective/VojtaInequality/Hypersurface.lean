module
public import AbcConjecture.NumberFields.Vojta.Effective.FrameInequality.Statement

public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
open AbcVojtaHyperbolicity NumberField Height MvPolynomial Module AbcNumberFields.V.EffectiveHeightInequalities

namespace HypersurfaceWith

def coeffSum {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeffSum_eq_of_subset {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    coeffSum P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem coeffSum_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffSum (P + Q) ≤ coeffSum P + coeffSum Q := by
  classical
  rw [coeffSum_eq_of_subset (P + Q) _ support_add, coeffSum_eq_of_subset P (P.support ∪ Q.support)
    Finset.subset_union_left, coeffSum_eq_of_subset Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem coeffSum_sum_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffSum (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffSum]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeffSum_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coeffSum_monomial {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : coeffSum (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coeffSum]
  · simp [coeffSum, support_monomial, hc]

theorem coeffSum_neg {σ : Type} (P : MvPolynomial σ ℤ) : coeffSum (-P) = coeffSum P := by
  simp [coeffSum, support_neg]

theorem coeffSum_rename_le {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) : coeffSum (rename e P) ≤ coeffSum P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeffSum_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, coeffSum_monomial]

theorem bounded_rename {σ τ : Type} {g : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ} (h : Bounded g P) :
    Bounded g (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (coeffSum_rename_le e P).trans h.2⟩

theorem bounded_neg {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) : Bounded g (-P) :=
  ⟨(totalDegree_neg P).le.trans h.1, (coeffSum_neg P).le.trans h.2⟩


end HypersurfaceWith

end AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities

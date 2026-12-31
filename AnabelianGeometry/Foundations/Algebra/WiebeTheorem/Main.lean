import Mathlib
import AnabelianGeometry.Foundations.Curves.ThetaSetProper.Statements
import AnabelianGeometry.Foundations.Algebra.WiebeTheorem.KoszulSyzygies
import AnabelianGeometry.Foundations.Algebra.WiebeTheorem.Determinant

noncomputable section

namespace PadicSections
namespace G

open MvPowerSeries Matrix

theorem prod_X_pow_eq_monomial₃ {k : Type} [Field k] {n : ℕ} (m : ℕ) (s : Finset (Fin n)) :
    (∏ i ∈ s, (X i : MvPowerSeries (Fin n) k) ^ m) =
      monomial (∑ i ∈ s, Finsupp.single i m) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, X_pow_eq, monomial_mul_monomial, one_mul]

theorem prod_X_pow_pred_notMem_span_X_pow {k : Type} [Field k] {n N : ℕ} (hN : 1 ≤ N) :
    (∏ i, (X i : MvPowerSeries (Fin n) k) ^ (N - 1)) ∉
      Ideal.span (Set.range fun i : Fin n => (X i : MvPowerSeries (Fin n) k) ^ N) := by
  classical
  intro hmem
  set e : Fin n →₀ ℕ := ∑ i, Finsupp.single i (N - 1) with he
  have hei : ∀ i, e i = N - 1 := by
    intro i
    rw [he, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq' Finset.univ i (fun _ => N - 1), if_pos (Finset.mem_univ _)]
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  have h1 : coeff e (∏ i, (X i : MvPowerSeries (Fin n) k) ^ (N - 1)) = 1 := by
    rw [prod_X_pow_eq_monomial₃, ← he, coeff_monomial_same]
  have h0 : coeff e (∑ i, c i * (X i : MvPowerSeries (Fin n) k) ^ N) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [X_pow_eq, coeff_mul_monomial, if_neg]
    rw [Finsupp.single_le_iff, hei]
    omega
  rw [hc, h1] at h0
  exact one_ne_zero h0

end G
end PadicSections

import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.G

namespace IteratedDerivationBound

open MvPolynomial

abbrev P5 : Type := MvPolynomial (Fin 5) ℤ

theorem D_apply (f : P5) : IsogenyEstimate.D ℤ f = pderiv 0 f - (2 * IsogenyEstimate.VariableA ℤ ^ 2 * (2 * IsogenyEstimate.VariableL ℤ - 1)) * pderiv 1 f +
    IsogenyEstimate.VariableA ℤ * ((IsogenyEstimate.VariableP ℤ ^ 2 - IsogenyEstimate.VariableQ ℤ) * pderiv 2 f + (4 * (IsogenyEstimate.VariableP ℤ * IsogenyEstimate.VariableQ ℤ - IsogenyEstimate.VariableR ℤ)) * pderiv 3 f +
      (6 * (IsogenyEstimate.VariableP ℤ * IsogenyEstimate.VariableR ℤ - IsogenyEstimate.VariableQ ℤ ^ 2)) * pderiv 4 f) + IsogenyEstimate.cY ℤ * pderiv 2 f := by
  simp only [IsogenyEstimate.D, IsogenyEstimate.e, IsogenyEstimate.ff, Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply,
    smul_eq_mul]

theorem totalDegree_add_le_of_le {a b : P5} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a + b).totalDegree ≤ n :=
  (totalDegree_add a b).trans (max_le ha hb)

theorem totalDegree_sub_le_of_le {a b : P5} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a - b).totalDegree ≤ n :=
  (totalDegree_sub a b).trans (max_le ha hb)

theorem totalDegree_mul_le_of_le {a b : P5} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a * b).totalDegree ≤ p + q :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem totalDegree_pow_le_of_le {a : P5} {p : ℕ} (n : ℕ) (ha : a.totalDegree ≤ p) :
    (a ^ n).totalDegree ≤ n * p :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem totalDegree_X_le_one₃ (i : Fin 5) : (X i : P5).totalDegree ≤ 1 := by
  rw [totalDegree_X]

theorem totalDegree_ofNat_le_zero₂ (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : P5).totalDegree ≤ 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem totalDegree_one_le_zero : (1 : P5).totalDegree ≤ 0 := by
  rw [totalDegree_one]

theorem totalDegree_pderiv_le_sub_one₂ (i : Fin 5) (f : P5) : (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine totalDegree_finsetSum_le fun m hm => ?_
  by_cases hmi : m i = 0
  · rw [hmi, Nat.cast_zero, mul_zero, monomial_zero, totalDegree_zero]
    exact Nat.zero_le _
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]
      omega
    have hsplit : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
    have hsum : (m.sum fun _ e => e) = ((m - Finsupp.single i 1).sum fun _ e => e) + 1 := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    have := le_totalDegree hm
    have hb : ((m - Finsupp.single i 1).sum fun _ => id) = ((m - Finsupp.single i 1).sum fun _ e => e) := rfl
    omega

theorem totalDegree_derivation_le_add_two (f : P5) : (IsogenyEstimate.D ℤ f).totalDegree ≤ f.totalDegree + 2 := by
  rcases Nat.eq_zero_or_pos f.totalDegree with h0 | hpos
  · rw [totalDegree_eq_zero_iff_eq_C.mp h0, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap,
      totalDegree_zero]
    exact Nat.zero_le _
  · have hp : ∀ k : Fin 5, (pderiv k f).totalDegree ≤ f.totalDegree - 1 := fun k => totalDegree_pderiv_le_sub_one₂ k f
    have key : (IsogenyEstimate.D ℤ f).totalDegree ≤ 3 + (f.totalDegree - 1) := by
      rw [D_apply]
      refine totalDegree_add_le_of_le (totalDegree_add_le_of_le (totalDegree_sub_le_of_le ?_ ?_) ?_) ?_
      · exact (hp 0).trans (by omega)
      · refine (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (totalDegree_ofNat_le_zero₂ 2) (totalDegree_pow_le_of_le 2 (totalDegree_X_le_one₃ 1)))
          (totalDegree_sub_le_of_le (totalDegree_mul_le_of_le (totalDegree_ofNat_le_zero₂ 2) (totalDegree_X_le_one₃ 0)) (totalDegree_one_le_zero.trans (Nat.zero_le 1)))) (hp 1)).trans ?_
        omega
      · refine (totalDegree_mul_le_of_le (totalDegree_X_le_one₃ 1) (totalDegree_add_le_of_le (n := 2 + (f.totalDegree - 1)) (totalDegree_add_le_of_le ?_ ?_) ?_)).trans
          (Nat.le_of_eq (by omega))
        · exact (totalDegree_mul_le_of_le (totalDegree_sub_le_of_le (totalDegree_pow_le_of_le 2 (totalDegree_X_le_one₃ 2)) ((totalDegree_X_le_one₃ 3).trans (by omega))) (hp 2)).trans
            (by omega)
        · exact (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (totalDegree_ofNat_le_zero₂ 4)
            (totalDegree_sub_le_of_le (totalDegree_mul_le_of_le (totalDegree_X_le_one₃ 2) (totalDegree_X_le_one₃ 3)) ((totalDegree_X_le_one₃ 4).trans (by omega)))) (hp 3)).trans
            (by omega)
        · exact (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (totalDegree_ofNat_le_zero₂ 6)
            (totalDegree_sub_le_of_le (totalDegree_mul_le_of_le (totalDegree_X_le_one₃ 2) (totalDegree_X_le_one₃ 4)) (totalDegree_pow_le_of_le 2 (totalDegree_X_le_one₃ 3)))) (hp 4)).trans (by omega)
      · exact (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (totalDegree_X_le_one₃ 1) (totalDegree_X_le_one₃ 0)) (totalDegree_sub_le_of_le (totalDegree_X_le_one₃ 0)
          (totalDegree_one_le_zero.trans (Nat.zero_le 1)))) (hp 2)).trans (by omega)
    omega

end IteratedDerivationBound

open MvPolynomial IteratedDerivationBound

end IsogenyEstimate.G

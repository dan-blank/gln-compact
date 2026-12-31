import ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.ColumnUnipotent
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

theorem extendByZeroFin_vecMul_lowerLeftUnipotent (n r : ℕ) (hrn : r ≤ n) (X : Fin (n - r) → Fin r → Q.y.K) (v : Fin r → Q.x.K) :
    extendByZeroFin n v ᵥ* Q.sX n r X = extendByZeroFin n v := by
  funext c
  simp only [vecMul, dotProduct]
  rw [sum_lt hrn _ (fun k hk => by simp [extendByZeroFin, show ¬ k.val < r by omega])]
  simp only [extendByZeroFin, QS.sX, Matrix.of_apply, Fin.val_castLE, Fin.is_lt, dif_pos]
  by_cases hc : c.val < r
  · rw [dif_pos hc, Finset.sum_eq_single ⟨c.val, hc⟩]
    · simp
    · intro b _ hb
      rw [if_neg (fun h => hb (Fin.ext (by simpa [Fin.ext_iff] using h))), dif_neg (by simp only [not_and]; intro h; omega),
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hc]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg (fun h => hc (by rw [← h]; simp)), dif_neg (by simp only [not_and]; intro h; omega), mul_zero]

theorem lowerLeftUnipotent_mulVec_basisVec (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) (i : ℕ) (hi : r ≤ i) :
    Q.sX n r X *ᵥ ev n i = ev n i := by
  funext c
  simp only [mulVec, dotProduct, ev]
  by_cases hin : i < n
  · rw [Finset.sum_eq_single ⟨i, hin⟩ (fun b _ hb => by
        rw [if_neg (fun h => hb (Fin.ext h)), mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [if_true, mul_one, QS.sX, Matrix.of_apply]
    by_cases hc : c.val = i
    · rw [if_pos (Fin.ext hc), if_pos hc]
    · rw [if_neg (fun h => hc (by rw [h])), if_neg hc, dif_neg (by simp only [not_and]; intro _; omega)]
  · rw [Finset.sum_eq_zero (fun k _ => by rw [if_neg (by omega), mul_zero]), if_neg (by omega)]

theorem sX_shiftedIndicatorMatrix_pred (n r j : ℕ) (h2r : 2 * r < n) (hrj : r < j) (hjn : j < n) (hl : n < j + r) :
    Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) =
      lowerUnipotentRow n r j (fun c : Fin r => if c.val + 1 = j + r - n then 2 * Q.dv else 0) * Q.sX n r (Q.shiftedIndicatorMatrix n r j) := by
  rw [rowUnipotent_mul n r j hrj, extendByZeroFin_vecMul_lowerLeftUnipotent Q n r (by omega)]
  ext i c
  simp only [QS.sX, QS.shiftedIndicatorMatrix, Matrix.of_apply, Matrix.add_apply, vecMulVec_apply, ev, extendByZeroFin]
  split_ifs <;> first | (exfalso; omega) | simp

def oneAddRowMatrix {K : Type} [Field K] (n i : ℕ) (w : Fin n → K) : Matrix (Fin n) (Fin n) K := 1 + vecMulVec (ev n i) w

theorem oneAddRowMatrix_mul_lowerLeftUnipotent (n r j : ℕ) (hrj : r < j) (hjn : j ≤ n) (X : Fin (n - r) → Fin r → Q.y.K) (w : Fin n → Q.x.K)
    (v : Fin r → Q.x.K) (hv : extendByZeroFin n v = w ᵥ* (Q.sX n r X - 1)) :
    oneAddRowMatrix n (j - 1) w * Q.sX n r X = lowerUnipotentRow n r j v * Q.sX n r X * oneAddRowMatrix n (j - 1) w := by
  have hS : Q.sX n r X *ᵥ ev n (j - 1) = ev n (j - 1) := lowerLeftUnipotent_mulVec_basisVec Q n r X _ (by omega)
  have hR : lowerUnipotentRow n r j v *ᵥ ev n (j - 1) = ev n (j - 1) := by
    rw [rowUnipotent_eq_one_add_vecMulVec n r j hrj, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, extendByZeroFin_dotProduct_basisVec n v _ (by omega)]
    simp
  rw [oneAddRowMatrix, Matrix.add_mul, Matrix.one_mul, Matrix.vecMulVec_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec,
    ← Matrix.mulVec_mulVec, hS, hR, rowUnipotent_mul n r j hrj, extendByZeroFin_vecMul_lowerLeftUnipotent Q n r (by omega), hv, add_assoc, ← vecMulVec_add]
  congr 2
  rw [Matrix.vecMul_sub, Matrix.vecMul_one]
  abel

theorem upperRightUnipotent_mulVec_basisVec (n r j : ℕ) (z : Fin r × Fin (n - j - 1) → Q.x.K) (i : ℕ) (hi : i ≤ j) :
    Q.nZS n r j z *ᵥ ev n i = ev n i := by
  funext c
  simp only [mulVec, dotProduct, ev]
  by_cases hin : i < n
  · rw [Finset.sum_eq_single ⟨i, hin⟩ (fun b _ hb => by
        rw [if_neg (fun h => hb (Fin.ext h)), mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [if_true, mul_one, QS.nZS, Matrix.of_apply]
    by_cases hc : c.val = i
    · rw [if_pos (Fin.ext hc), if_pos hc]
    · rw [if_neg (fun h => hc (by rw [h])), if_neg hc, dif_neg (by simp only [not_and]; intro _; omega)]
  · rw [Finset.sum_eq_zero (fun k _ => by rw [if_neg (by omega), mul_zero]), if_neg (by omega)]

end ArtinGaloisProofs.StepLeftSideReduction

import ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.ColumnUnipotent
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitStepPositive
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

theorem upperRightUnipotent_mulVec_padZeroVec (n r j : ℕ) (hrj : r ≤ j) (hrn : r ≤ n) (z : Fin r × Fin (n - j - 1) → Q.x.K) (ζ : Fin r → Q.x.K) :
    Q.nZS n r j z *ᵥ padZeroVec n ζ = padZeroVec n ζ := by
  funext c
  simp only [mulVec, dotProduct]
  rw [sum_lt hrn _ (fun k hk => by simp [padZeroVec, show ¬ k.val < r by omega])]
  · simp only [padZeroVec, QS.nZS, Matrix.of_apply, Fin.val_castLE, Fin.is_lt, dif_pos]
    by_cases hc : c.val < r
    · rw [dif_pos hc, Finset.sum_eq_single ⟨c.val, hc⟩]
      · simp
      · intro b _ hb
        rw [if_neg (fun h => hb (Fin.ext (by simpa [Fin.ext_iff] using h.symm))), dif_neg (by simp only [not_and]; intro _; omega),
          zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hc]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg (fun h => hc (by rw [h]; simp)), dif_neg (by simp only [not_and]; intro h; omega), zero_mul]

theorem upperRightUnipotent_mul_unipotentCol (n r j : ℕ) (hrj : r ≤ j) (hjn : j + 1 < n) (z : Fin r × Fin (n - (j + 1) - 1) → Q.x.K)
    (ζ : Fin r → Q.x.K) :
    Q.nZS n r (j + 1) z * upperUnipotentColumn n r (j + 1) ζ = Q.nZS n r j
      (fun p => if h : p.2.val = 0 then ζ p.1 else z (p.1, ⟨p.2.val - 1, by omega⟩)) := by
  rw [mul_unipotentCol n r (j + 1) (by omega), upperRightUnipotent_mulVec_padZeroVec Q n r (j + 1) (by omega) (by omega)]
  ext i c
  simp only [QS.nZS, Matrix.of_apply, Matrix.add_apply, vecMulVec_apply, ev, padZeroVec]
  split_ifs <;> first | (exfalso; omega) | (simp_all; done) | (rw [mul_zero, add_zero]; congr 3)

end ArtinGaloisProofs.SplitOrbitStepPositive

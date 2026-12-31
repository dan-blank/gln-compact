import ForMathlib.NumberField.Order

open Module Function Real IsDedekindDomain

namespace NumberField

noncomputable def logRootDiscr (K : Type*) [Field K] [NumberField K] : ℝ :=
  log |(discr K : ℝ)| / finrank ℚ K

noncomputable def logDegreeRootDiscr (K : Type*) [Field K] [NumberField K] : ℝ :=
  8 * (1 + log (finrank ℚ K)) + logRootDiscr K

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

variable (K)

theorem finrank_mul_logRootDiscr : finrank ℚ K * logRootDiscr K = log |(discr K : ℝ)| :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr finrank_pos.ne')

theorem log_abs_discr_nonneg : 0 ≤ log |(discr K : ℝ)| := by
  simpa using log_intCast_nonneg (discr K)

theorem logRootDiscr_nonneg : 0 ≤ logRootDiscr K :=
  div_nonneg (log_abs_discr_nonneg K) (Nat.cast_nonneg _)

@[simp] theorem logRootDiscr_rat : logRootDiscr ℚ = 0 := by
  simp [logRootDiscr]

theorem one_le_logDegreeRootDiscr : 1 ≤ logDegreeRootDiscr K := by
  rw [logDegreeRootDiscr]
  linarith [log_natCast_nonneg (finrank ℚ K), logRootDiscr_nonneg K]

theorem logRootDiscr_le_logDegreeRootDiscr : logRootDiscr K ≤ logDegreeRootDiscr K :=
  le_add_of_nonneg_left (by positivity)

theorem one_le_one_add_log_finrank : 1 ≤ 1 + log (finrank ℚ K) :=
  le_add_of_nonneg_right (log_natCast_nonneg _)

noncomputable def degreeDiscrError (B : ℕ) : ℝ := (1 + log (finrank ℚ K)) ^ B + logRootDiscr K

theorem one_add_log_pow_le_degreeDiscrError (B : ℕ) :
    (1 + log (finrank ℚ K)) ^ B ≤ degreeDiscrError K B :=
  le_add_of_nonneg_right (logRootDiscr_nonneg K)

theorem one_le_degreeDiscrError (B : ℕ) : 1 ≤ degreeDiscrError K B :=
  (one_le_pow₀ (one_le_one_add_log_finrank K)).trans (one_add_log_pow_le_degreeDiscrError K B)

theorem logDegreeRootDiscr_le_mul_degreeDiscrError {B : ℕ} (hB : 0 < B) :
    logDegreeRootDiscr K ≤ 8 * degreeDiscrError K B := by
  grw [logDegreeRootDiscr, degreeDiscrError, ← le_self_pow₀ (one_le_one_add_log_finrank K) hB.ne']
  linarith [logRootDiscr_nonneg K]

end NumberField

namespace IntermediateField

open NumberField

variable {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {K L M : IntermediateField ℚ Ω} [NumberField K]
  [NumberField L] [NumberField M] {d d' : ℕ} {ε ε' : ℝ}

variable (K L d ε) in
structure IsBoundedExtension : Prop where
  le : K ≤ L
  finrank_le : finrank ℚ L ≤ d * finrank ℚ K
  logRootDiscr_le : logRootDiscr L ≤ logRootDiscr K + ε

theorem IsBoundedExtension.mono (h : K.IsBoundedExtension L d ε) (hd : d ≤ d') (hε : ε ≤ ε') :
    K.IsBoundedExtension L d' ε' :=
  ⟨h.le, by grw [h.finrank_le, hd], by grw [h.logRootDiscr_le, hε]⟩

theorem IsBoundedExtension.trans (h : K.IsBoundedExtension L d ε)
    (h' : L.IsBoundedExtension M d' ε') :
    K.IsBoundedExtension M (d' * d) (ε + ε') :=
  ⟨h.le.trans h'.le, by grw [h'.finrank_le, h.finrank_le, mul_assoc],
    by grw [h'.logRootDiscr_le, h.logRootDiscr_le, add_assoc]⟩

end IntermediateField

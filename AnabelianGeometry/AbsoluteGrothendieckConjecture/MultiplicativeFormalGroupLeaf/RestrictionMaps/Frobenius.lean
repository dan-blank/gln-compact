import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.Defs
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.BinomialExponential

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps

noncomputable section

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample

section Series

open PowerSeries

variable {Cp : Type} [Field Cp] [CharZero Cp]

theorem log_subst_one_add_X_pow_sub_one (m : ℕ) (hm : m ≠ 0) :
    (log Cp).subst ((1 + X) ^ m - 1 : PowerSeries Cp) = (m : Cp) • log Cp := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hq0 : constantCoeff ((1 + X) ^ (k + 1) - 1 : PowerSeries Cp) = 0 := by simp
  have hq : HasSubst ((1 + X) ^ (k + 1) - 1 : PowerSeries Cp) := HasSubst.of_constantCoeff_zero' hq0
  have h1X : (1 + X : PowerSeries Cp) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  apply PowerSeries.derivative.ext
  · apply mul_left_cancel₀ h1X
    have hs : ((1 + X) * CompatibilityTheory.PowerSeries.derivative Cp (log Cp)).subst ((1 + X) ^ (k + 1) - 1 : PowerSeries Cp) =
        (1 + X) ^ (k + 1) *
          (CompatibilityTheory.PowerSeries.derivative Cp (log Cp)).subst ((1 + X) ^ (k + 1) - 1 : PowerSeries Cp) := by
      rw [← coe_substAlgHom hq, map_mul, map_add, map_one, coe_substAlgHom, subst_X hq]
      ring
    rw [one_add_X_mul_dlog,
      show subst ((1 + X) ^ (k + 1) - 1 : PowerSeries Cp) (1 : PowerSeries Cp) = 1 by
        rw [← coe_substAlgHom hq, map_one]] at hs
    have hdq : CompatibilityTheory.PowerSeries.derivative Cp ((1 + X) ^ (k + 1) - 1 : PowerSeries Cp) =
        ((k : PowerSeries Cp) + 1) * (1 + X) ^ k := by
      rw [map_sub, derivative_pow, map_add, derivative_X, Derivation.map_one_eq_zero]
      push_cast
      simp
    rw [derivative_subst hq, hdq, Derivation.map_smul, smul_eq_C_mul, map_natCast]
    push_cast
    linear_combination (-((k : PowerSeries Cp) + 1)) * hs -
      ((k : PowerSeries Cp) + 1) * one_add_X_mul_dlog (Cp := Cp)
  · rw [show constantCoeff (subst ((1 + X) ^ (k + 1) - 1 : PowerSeries Cp) (log Cp)) = 0 from
      constantCoeff_subst_eq_zero hq0 _ (constantCoeff_log (A := Cp))]
    simp

theorem one_add_X_pow_sub_one_eq_subst (m : ℕ) :
    ((1 + MvPowerSeries.X (0 : Fin 1)) ^ m - 1 : MvPowerSeries (Fin 1) Cp) =
      PowerSeries.subst (MvPowerSeries.X (0 : Fin 1)) ((1 + X) ^ m - 1 : PowerSeries Cp) := by
  rw [← PowerSeries.coe_substAlgHom (R := Cp) (PowerSeries.HasSubst.X (S := Cp) (0 : Fin 1)), map_sub, map_pow, map_add, map_one,
    coe_substAlgHom, subst_X (PowerSeries.HasSubst.X (S := Cp) (0 : Fin 1))]

theorem hasSubst_one_add_X_pow_sub_one₂ (m : ℕ) : MvPowerSeries.HasSubst
    (fun _ : Fin 1 => ((1 + MvPowerSeries.X (0 : Fin 1)) ^ m - 1 : MvPowerSeries (Fin 1) Cp)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => by simp

theorem subst_one_add_X_pow_sub_one_logOneAddSeries (m : ℕ) (hm : m ≠ 0) :
    MvPowerSeries.subst
        (fun _ : Fin 1 => ((1 + MvPowerSeries.X (0 : Fin 1)) ^ m - 1 : MvPowerSeries (Fin 1) Cp))
        (logOneAddSeries (Cp := Cp)) = MvPowerSeries.C (m : Cp) * logOneAddSeries := by
  have hq : HasSubst ((1 + X) ^ m - 1 : PowerSeries Cp) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  rw [logOneAddSeries_eq (Cp := Cp), PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.X (S := Cp) (0 : Fin 1)).const (hasSubst_one_add_X_pow_sub_one₂ m)]
  simp only [MvPowerSeries.subst_X (hasSubst_one_add_X_pow_sub_one₂ m)]
  rw [← PowerSeries.subst_def, one_add_X_pow_sub_one_eq_subst,
    ← PowerSeries.subst_comp_subst_apply hq (PowerSeries.HasSubst.X (S := Cp) (0 : Fin 1)),
    log_subst_one_add_X_pow_sub_one m hm, ← PowerSeries.coe_substAlgHom (R := Cp) (PowerSeries.HasSubst.X (S := Cp) (0 : Fin 1)), map_smul,
    coe_substAlgHom, MvPowerSeries.smul_eq_C_mul]
  rfl

theorem subst_one_add_X_pow_sub_one_expMulLog (m : ℕ) (hm : m ≠ 0) (c : Cp) :
    MvPowerSeries.subst
        (fun _ : Fin 1 => ((1 + MvPowerSeries.X (0 : Fin 1)) ^ m - 1 : MvPowerSeries (Fin 1) Cp))
        (expMulLog c) = expMulLog ((m : Cp) * c) := by
  rw [expMulLog, PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply
    (hasSubst_L (Cp := Cp)).const (hasSubst_one_add_X_pow_sub_one₂ m)]
  simp only [subst_one_add_X_pow_sub_one_logOneAddSeries m hm]
  rw [← PowerSeries.subst_def]
  exact subst_C_mul_logOneAddSeries_exp _ _

end Series

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps

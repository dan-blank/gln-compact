import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.MatrixIntegrality

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

section Tilt

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb)

theorem tilt_sharp_zero : TD.sharp 0 = 0 := by
  have := TD.sharp_norm 0
  rw [norm_zero] at this
  exact norm_eq_zero.1 this

theorem tilt_sharp_inv {x : Cb} (hx : x ≠ 0) : TD.sharp x⁻¹ = (TD.sharp x)⁻¹ := by
  have h : TD.sharp x * TD.sharp x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  exact (eq_inv_of_mul_eq_one_right h)

theorem norm_sharp_natCast_sub_le (m : ℕ) : ‖TD.sharp (m : Cb) - (m : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have hp : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  induction m with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, tilt_sharp_zero, sub_zero, norm_zero]; exact hp
  | succ m ih =>
    have h1 : ‖TD.sharp ((m : Cb) + 1) - TD.sharp (m : Cb) - TD.sharp 1‖ ≤ (p : ℝ)⁻¹ :=
      TD.sharp_add _ _ (IsUltrametricDist.norm_natCast_le_one Cb m) (by rw [norm_one])
    rw [map_one] at h1
    have e : TD.sharp ((m + 1 : ℕ) : Cb) - ((m + 1 : ℕ) : ℂ_[p]) =
        (TD.sharp ((m : Cb) + 1) - TD.sharp (m : Cb) - 1) + (TD.sharp (m : Cb) - (m : ℂ_[p])) := by
      push_cast; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ih)

theorem iterateFrobeniusEquiv_symm_smul (N : ℕ) (σ : baseGaloisGroup p) (x : Cb) :
    (iterateFrobeniusEquiv Cb p N).symm (σ • x) = σ • (iterateFrobeniusEquiv Cb p N).symm x := by
  rw [RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← smul_pow',
    ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

end Tilt

theorem padicIntReduction_eq_toZMod_val (Cb : Type) [Field Cb] [CharP Cb p] (x : ℤ_[p]) :
    padicIntReduction p Cb x = ((PadicInt.toZMod x).val : Cb) := by
  unfold padicIntReduction
  rw [RingHom.comp_apply, ← map_natCast (ZMod.castHom (dvd_refl p) Cb), ZMod.natCast_zmod_val]

theorem norm_iota_sub_toZMod_val_le (x : ℤ_[p]) :
    ‖(rankOneBaseCp p).ι x - (((PadicInt.toZMod x).val : ℕ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  rw [← map_natCast (rankOneBaseCp p).ι, ← map_sub, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
  have hm := PadicInt.toZMod_spec x
  rw [ZMod.cast_eq_val] at hm
  have hlt : ‖x - ((PadicInt.toZMod x).val : ℤ_[p])‖ < 1 := PadicInt.mem_nonunits.1 hm
  have := (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one _ (-1)).2 (by simpa using hlt)
  simpa using this

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

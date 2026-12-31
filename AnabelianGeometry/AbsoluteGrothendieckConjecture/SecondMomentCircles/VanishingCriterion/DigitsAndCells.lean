import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def padicDigits (n : ℕ) (x : ℤ_[p]) : ℕ := (PadicInt.toZModPow n x).val

instance instNeZeroPrimePowDigits (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩

theorem padicDigits_lt (n : ℕ) (x : ℤ_[p]) : padicDigits n x < p ^ n := ZMod.val_lt _

theorem toZModPow_eq_iff_norm_sub_le_zpow (n : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ ‖x - y‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero]

theorem padicDigits_eq_iff (n : ℕ) (x y : ℤ_[p]) :
    padicDigits n x = padicDigits n y ↔ ‖x - y‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [← toZModPow_eq_iff_norm_sub_le_zpow, padicDigits, padicDigits, (ZMod.val_injective (p ^ n)).eq_iff]

theorem isLocallyConstant_padicDigits (n : ℕ) : IsLocallyConstant (padicDigits (p := p) n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
  filter_upwards [Metric.ball_mem_nhds x hpos] with y hy
  rw [padicDigits_eq_iff]
  rw [Metric.mem_ball, dist_eq_norm] at hy
  exact hy.le

def residueCellIndicator (n a : ℕ) : LocallyConstant ℤ_[p] ℂ_[p] :=
  ⟨fun x => if padicDigits n x = a then 1 else 0, (isLocallyConstant_padicDigits n).comp (fun k => if k = a then (1 : ℂ_[p]) else 0)⟩

@[simp] theorem residueCellIndicator_apply (n a : ℕ) (x : ℤ_[p]) :
    residueCellIndicator (p := p) n a x = if padicDigits n x = a then 1 else 0 := rfl

end
end AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion

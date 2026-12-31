import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.HaarAverages

namespace AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def latticeDiagonalMap {ι : Type} (c : ι → ℤ_[p]) : Lat p ι →ₗ[ℤ_[p]] Lat p ι where
  toFun x := fun i => c i * x i
  map_add' x y := funext fun i => by simp [mul_add]
  map_smul' a x := funext fun i => by simp [smul_eq_mul]; ring

@[simp] theorem latticeDiagonalMap_apply {ι : Type} (c : ι → ℤ_[p]) (x : Lat p ι) (i : ι) :
    latticeDiagonalMap c x i = c i * x i := rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem isLocallyConstant_latticeReduction (n : ℕ) : IsLocallyConstant (latticeResidues (p := p) (ι := ι) n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
  filter_upwards [Metric.ball_mem_nhds x hpos] with y hy
  rw [latticeReduction_eq_iff]
  rw [Metric.mem_ball, dist_pi_lt_iff hpos] at hy
  intro i
  have := hy i
  rw [dist_eq_norm] at this
  exact this.le

def residueCellIndicator₂ (n : ℕ) (r : ι → Fin (p ^ n)) : LocallyConstant (Lat p ι) ℂ_[p] :=
  ⟨fun x => if latticeResidues n x = r then 1 else 0,
    (isLocallyConstant_latticeReduction n).comp (fun k => if k = r then (1 : ℂ_[p]) else 0)⟩

@[simp] theorem χL_apply (n : ℕ) (r : ι → Fin (p ^ n)) (x : Lat p ι) :
    residueCellIndicator₂ n r x = if latticeResidues n x = r then 1 else 0 := rfl

end
end AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion

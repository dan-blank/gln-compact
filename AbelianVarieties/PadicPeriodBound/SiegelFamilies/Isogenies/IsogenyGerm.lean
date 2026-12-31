import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.ConvergentGerms
import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.TensorsAndAdjoint
import AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.LevelInvertible
import AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.PeriodBlocks

open MvPowerSeries Matrix Filter Complex
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.W
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g p l : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {io : ℂ →+* ℂ_[p]} {Z : Lin n g} {z w w' : Fin n → ℂ}
abbrev RectangularPeriodMatrix (g : ℕ) := Matrix (Fin g) (Fin (g + g)) ℂ
def rt (Q : RectangularPeriodMatrix g) : Mat ℂ g := Q.submatrix id (Fin.natAdd g)
def nz (Q : RectangularPeriodMatrix g) : Mat ℂ g := (rt Q)⁻¹ * Q.submatrix id (Fin.castAdd g)

theorem columnTransform_mul_left (A : Mat ℂ g) (Q : RectangularPeriodMatrix g) : rt (A * Q) = A * rt Q := submatrix_id_mul_columns _ _ _
theorem rightBlock_mul_periods (A X : Mat ℂ g) : rt (A * NormalizedPeriodMatrix X) = A := by rw [columnTransform_mul_left, rt, periodMatrix_submatrix_natAdd, Matrix.mul_one]
theorem normalize_mul_periods {A : Mat ℂ g} (h : A.det ≠ 0) (X : Mat ℂ g) : nz (A * NormalizedPeriodMatrix X) = X := by
  rw [nz, rightBlock_mul_periods, submatrix_id_mul_columns, periodMatrix_submatrix_castAdd, nonsing_inv_mul_cancel_left _ _ h.isUnit]
theorem mem_mul {a b c : Type} [Fintype b] {B : Subring (Fn n)} {M : (Fin n → ℂ) → Matrix a b ℂ} {N : (Fin n → ℂ) → Matrix b c ℂ}
    (h : ∀ i j, (fun τ => M τ i j) ∈ B) (h' : ∀ i j, (fun τ => N τ i j) ∈ B) (i j) : (fun τ => (M τ * N τ) i j) ∈ B := by
  convert sum_mem (t := Finset.univ) fun k _ => mul_mem (h i k) (h' k j) using 1
  funext τ; simp [mul_apply]
theorem ca_nz (R : Mat ℂ g →ₗ[ℂ] Fin n → ℂ) {Q : (Fin n → ℂ) → RectangularPeriodMatrix g} (h : ∀ i j, (fun τ => Q τ i j) ∈ GermsWithSeriesIn io (Cv n p)) (h0 : (rt (Q 0)).det ≠ 0) (i) :
    (fun τ => R (nz (Q τ)) i) ∈ GermsWithSeriesIn io (Cv n p) := by
  have := mem_mul (N := fun τ => (Q τ).submatrix id (Fin.castAdd g)) (inv_entry_mem_convergent_germs (M := fun τ => rt (Q τ)) (fun i j => h _ _) h0) fun i j => h _ _
  convert sum_mem (t := Finset.univ) fun a _ => sum_mem (t := Finset.univ) fun b _ => mul_mem (this a b) (const_mem_convergentGerms (R (single a b 1) i)) using 1
  funext τ
  conv_lhs => rw [matrix_eq_sum_single (nz (Q τ))]
  simp only [map_sum, Finset.sum_apply, Pi.mul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_one (nz _ a b), ← smul_eq_mul, ← smul_single, map_smul]; rfl

theorem hom_iff {φ : Mx g ℤ} : Hom Φ w w' φ ↔ ∃ A : Mat ℂ g, Φ.P w' * φ.map ((↑) : ℤ → ℂ) = A * Φ.P w := Iff.rfl
variable (f : Φ.Fam l)
include f
theorem per_eq (hz : z ∈ Φ.T) (i j) : (fun y => Φ.per y i j) = ∑ s, (fun y => (Φ.per y * (Φ.per z)⁻¹) i s) * fun _ => Φ.per z s j := by
  funext y
  conv_lhs => rw [← nonsing_inv_mul_cancel_right _ (Φ.per y) (f.per_unit hz), mul_apply]
  simp
theorem fullPeriodMatrix_entry_mem_admissible (hz : z ∈ Φ.T) (h : Φ.Good io z) (i j) : (fun y => Φ.per y i j) ∈ Φ.SlowGrowthSubring io z := by
  obtain ⟨C, h⟩ := h.2.2.2
  exact per_eq f hz i j ▸ sum_mem fun s _ => mul_mem (f.period_frame_mem_admissible hz h i s) (const_mem_admissible _)
theorem val_per (hz : z ∈ Φ.T) (h : Φ.Good io z) {x} (hx : Φ.Near io z x) :
    (of fun i j => Φ.val io z x fun y => Φ.per y i j) = Jm Φ io z x * (Φ.per z).map io := by
  obtain ⟨C, h'⟩ := h.2.2.2
  ext i j
  have : (⟨_, fullPeriodMatrix_entry_mem_admissible f hz h i j⟩ : Φ.SlowGrowthSubring io z) = ∑ s, ⟨_, f.period_frame_mem_admissible hz h' i s⟩ * ⟨_, const_mem_admissible (Φ.per z s j)⟩ :=
    Subtype.ext (by simpa using per_eq f hz i j)
  refine (congrArg (valHom hx) this).trans ?_
  rw [map_sum, mul_apply]
  exact Finset.sum_congr rfl fun s _ => (map_mul _ _ _).trans (congrArg _ (val_const _))
theorem sec_det (hz : z ∈ Φ.T) : (of fun e i => partialDerivAt i (fun ξ => Φ.sec z ξ e) 0).det ≠ 0 := by
  obtain ⟨a, b, c⟩ := f.chart.2 z hz
  refine (isUnit_det_of_left_inverse (B := of fun j e => partialDerivAt e (fun τ => Φ.y τ j) (Φ.sec z 0)) ?_).ne_zero
  ext j i
  refine (partialDeriv_comp_eq_sum (F := fun τ => Φ.y τ j) (by rw [b]; exact (analyticAt_pi_iff.1 (f.chart.1 z hz) j).differentiableAt) a.differentiableAt i).symm.trans ?_
  rw [(partialDeriv_eventuallyEq (A := (fun τ => Φ.y τ j) ∘ Φ.sec z) (B := fun ξ => Φ.y z j + ξ j) (c.mono fun ξ h => congrFun h j) i).eq_of_nhds, partialDeriv_const_add_coord]
  simp [one_apply, Pi.single_apply]

variable {c} (hS : Std Φ Z c)
include hS
theorem P_eq (hz : z ∈ Φ.T) : ∃ A : Mat ℂ g, A.det ≠ 0 ∧ Φ.P z = A * NormalizedPeriodMatrix (Z z) := by
  obtain ⟨A, e⟩ := (hS.sieg z hz).2
  obtain ⟨Θ, -, -, hP, -⟩ := f.klein z hz
  refine ⟨A, ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun v => ?_)).ne_zero, e⟩
  obtain ⟨x, hx⟩ := Θ.onto v
  exact ⟨NormalizedPeriodMatrix (Z z) *ᵥ rc x, by rw [mulVec_mulVec, ← e, ← hP, hx]⟩
omit hS

end MumfordTateTateForms.LG.LevelRing.W

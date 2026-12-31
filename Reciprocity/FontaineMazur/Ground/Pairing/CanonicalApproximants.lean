import Reciprocity.FontaineMazur.Ground.Pairing.BarycentreSum

noncomputable section

open Set Filter Topology MetricLattice RealFiltration EuclideanCone
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {E F P : Bundle Λ} {δ : Λ} {y u u' : RealFiltration E.Sub} {h : ℝ}

def approximant (δ : Λ) (x : RealFiltration E.Sub) : RealFiltration E.Sub :=
  ‖δ‖₊⁻¹ • barycentre {()} (fun _ => δ) fun _ => x

variable [E.IsNeutral] [F.IsNeutral] [P.IsNeutral]

section

variable (hδ : 0 < δ) (x x' : RealFiltration E.Sub)
include hδ

private theorem apart_unit : Depth.Apart {()} fun _ => δ := ⟨fun _ _ => hδ.le, by simp⟩

private theorem coe_nnnorm_depth : (‖δ‖₊ : ℝ) = size δ := norm_eq_size hδ.le

theorem isBarycentre_approximant : IsBarycentre (pairing δ · x) (‖δ‖₊ • approximant δ x) := by
  rw [approximant, smul_inv_smul₀ (nnnorm_ne_zero_iff.2 hδ.ne')]
  simpa using isBarycentre_barycentre (apart_unit hδ) fun _ => x

theorem pairing_le_inner_approximant (hy : HtLE y h) : pairing δ y x ≤ size δ * ⟪y, approximant δ x⟫ + h := by
  simpa only [EuclideanCone.inner_smul_right, coe_nnnorm_depth hδ, sub_le_iff_le_add] using
    (isBarycentre_approximant hδ x).le_inner hy

theorem htLE_approximant_pairing :
    HtLE (approximant δ x) (pairing δ (approximant δ x) x - size δ * ‖approximant δ x‖ ^ 2) := by
  have pos := size_pos hδ
  have := (isBarycentre_approximant hδ x).htLE.smul ‖δ‖₊⁻¹
  rw [inv_smul_smul₀ (nnnorm_ne_zero_iff.2 hδ.ne'), pairing_smul_left hδ.le, EuclideanCone.norm_smul, NNReal.coe_inv,
    coe_nnnorm_depth hδ] at this
  exact this.mono (le_of_eq (by field_simp))

theorem htLE_approximant : HtLE (approximant δ x) (size δ * (‖x‖ ^ 2 - ‖approximant δ x‖ ^ 2) / 2) :=
  (htLE_approximant_pairing hδ x).mono (by linarith [sub_nonneg.1 (defect_nonneg hδ.le (approximant δ x) x)])

theorem norm_approximant_le : ‖approximant δ x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (le_of_mul_le_mul_left (by linarith [(htLE_approximant hδ x).nonneg]) (size_pos hδ))
    (EuclideanCone.norm_nonneg x)

theorem dist_approximant_le : dist (approximant δ x) (approximant δ x') ≤ dist x x' := by
  rw [approximant, approximant, dist_smul_smul, NNReal.coe_inv, coe_nnnorm_depth hδ, inv_mul_le_iff₀ (size_pos hδ)]
  simpa using dist_barycentre_le (apart_unit hδ) (fun _ => x) fun _ => x'

theorem mean_approximant : (approximant δ x).mean = x.mean := by
  rw [approximant, mean_smul, NNReal.coe_inv, coe_nnnorm_depth hδ, mean_barycentre (apart_unit hδ)]
  simp [(size_pos hδ).ne']

theorem approximant_minimises (hy : HtLE y h) : size δ * (‖x‖ ^ 2 - ‖approximant δ x‖ ^ 2) / 2 +
    size δ * dist y (approximant δ x) ^ 2 / 2 ≤ h + defect δ y x := by
  rw [defect, dist_sq_eq]; linarith [pairing_le_inner_approximant hδ x hy]

theorem norm_sq_sub_approximant_le (hy : HtLE y h) :
    size δ * (‖x‖ ^ 2 - ‖approximant δ x‖ ^ 2) / 2 ≤ h + size δ * dist y x ^ 2 / 2 := by
  linarith [approximant_minimises hδ x hy, defect_le_dist_sq hδ.le y x,
    mul_nonneg (size_pos hδ).le (sq_nonneg (dist y (approximant δ x)))]

theorem htLE_approximant_of_near (hy : HtLE y h) : HtLE (approximant δ x) (h + size δ * dist y x ^ 2 / 2) :=
  (htLE_approximant hδ x).mono (norm_sq_sub_approximant_le hδ x hy)

theorem dist_approximant_self_le (hy : HtLE y h) : dist (approximant δ y) y ≤ √(2 * h / size δ) := by
  refine Real.le_sqrt_of_sq_le ((le_div_iff₀ (size_pos hδ)).2 ?_)
  have := approximant_minimises hδ y hy
  rw [defect, pairing_self hδ.le, dist_comm] at this
  linarith [(htLE_approximant hδ y).nonneg]

theorem dist_approximant_le_of_near (hy : HtLE y h) : dist (approximant δ x) x ≤ 2 * dist y x + √(2 * h / size δ) := by
  linarith [dist_triangle4 (approximant δ x) (approximant δ y) y x, dist_approximant_le hδ x y, dist_comm x y,
    dist_approximant_self_le hδ hy]

theorem approximant_mono : Monotone (approximant (E := E) δ) := fun _ _ le =>
  smul_le_smul_of_le _ (barycentre_mono (apart_unit hδ) fun _ _ => le)

theorem approximant_eq_self (hy : HtLE y 0) : approximant δ y = y := by
  simpa using dist_approximant_self_le hδ hy

theorem isBounded_approximant {R : ℝ} (hy : y.IsBounded R) : (approximant δ y).IsBounded R :=
  ⟨(approximant_eq_self hδ (htLE_const _)).ge.trans (approximant_mono hδ hy.1),
    (approximant_mono hδ hy.2).trans (approximant_eq_self hδ (htLE_const _)).le⟩

theorem approximant_filt (e : Embedding E F) : approximant δ (e.filt x) = e.filt (approximant δ x) := by
  rw [approximant, barycentre_filt (apart_unit hδ), approximant, e.filt_smul]

theorem approximant_sum (t : Tensor E F P) (y : RealFiltration F.Sub) :
    approximant δ (t.sum x y) = t.sum (approximant δ x) (approximant δ y) := by
  rw [approximant, barycentre_sum (apart_unit hδ), t.smul_sum]; rfl

variable {G : Ground Λ} {ι : Type*} [Countable ι]

end

end FontaineMazurTheory

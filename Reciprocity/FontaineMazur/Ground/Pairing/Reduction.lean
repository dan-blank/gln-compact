import Reciprocity.FontaineMazur.Ground.Pairing.Basic

noncomputable section

open Filter Topology MeasureTheory MetricLattice RealFiltration
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory

open Bundle Pairing

variable {Λ : DepthSpace} {E : Bundle Λ} {x : RealFiltration E.Sub} {δ η : Λ} {R a b c ε : ℝ}

namespace Pairing

theorem slice_inf_const (x : RealFiltration E.Sub) (hb : b ≤ c) (ha : c ≤ a) :
    slice x b a ⊓ const (c - b) = slice x b c := by
  ext t
  simp only [step_inf, step_slice, step_const]
  split_ifs <;> first | (exfalso; linarith) | simp

theorem slice_sup_const (x : RealFiltration E.Sub) (hb : b ≤ c) (a : ℝ) :
    slice x b a ⊔ const (c - b) = (slice x c a).translate (c - b) := by
  ext t
  simp only [step_sup, step_translate, step_slice, step_const, show t - (c - b) + c = t + b by ring]
  split_ifs <;> first | (exfalso; linarith) | simp

theorem pairing_slice_halving (hδ : 0 ≤ δ) (y x : RealFiltration E.Sub) (hb : b ≤ c) (ha : c ≤ a) :
    pairing δ y (slice x b c) + pairing δ y (slice x c a) ≤ 2 * pairing ((2⁻¹ : ℝ) • δ) y (slice x b a) := by
  have := (withoutContact_inf_sup hδ (slice x b a) (c - b)).concave hδ (s := 2⁻¹) (t := 2⁻¹) (by norm_num) y
  rw [← EuclideanCone.smul_coneAdd, inf_coneAdd_sup, slice_inf_const x hb ha, slice_sup_const x hb,
    pairing_smul_right hδ, pairing_translate_right hδ, pairing_translate_right (smul_nonneg (NNReal.coe_nonneg _) hδ),
    size_smul] at this
  push_cast at this
  linarith

theorem pairing_indicator_reduce (h : 0 < δ) (S T : E.Sub) :
    pairing δ (indicator S) (indicator T) = size δ * val (E.reduce h S ⊓ E.reduce h T) := by
  rw [pairing_indicator_indicator h.le, val_reduce_inf_reduce, mul_add, mul_div_cancel₀ _ (size_pos h).ne']

theorem pairing_sub_inner_reduce (hδ : 0 ≤ δ) (h : 0 < η) (hx : x.IsBounded R) (y : RealFiltration E.Sub) :
    pairing δ y x - size δ * ⟪y.map (E.reduce h), x.map (E.reduce h)⟫ =
      ∫ a, (pairing δ (indicator (y.step a)) x - size δ * ⟪indicator (E.reduce h (y.step a)), x.map (E.reduce h)⟫) := by
  rw [pairing_eq_lovasz_vol hδ hx, inner_eq_lovasz, lovasz, lovasz, ← integral_const_mul,
    ← integral_sub (y.integrable_layerCakeIntegrand (Lat.exists_lipschitzWith_vol _).choose_spec)
      ((integrable_layerCakeIntegrand_inner_indicator _ _).const_mul _)]
  congr 1 with a
  by_cases ha : a ≤ 0 <;> simp [layerCakeIntegrand, ha, inner_indicator_top, inner_indicator_bot, val_filtLat hδ hx,
    pairing_indicator_eq_vol hδ hx, step_map, mean_map]
  ring

end Pairing

theorem inner_reduce_le_pairing (hδ : 0 ≤ δ) (h : 0 < R • δ) (ge : const b ≤ x) (le : x ≤ const (b + R))
    (y : RealFiltration E.Sub) : size δ * ⟪y.map (E.reduce h), x.map (E.reduce h)⟫ ≤ pairing δ y x := by
  have hR : 0 < R := pos_of_mul_pos_left (size_smul R δ ▸ size_pos h) (size_nonneg hδ)
  have hx : x.IsBounded (|b| + R) := ⟨(Pairing.const_mono (by linarith [neg_abs_le b])).trans ge,
    le.trans (Pairing.const_mono (by linarith [le_abs_self b]))⟩
  rw [← sub_nonneg, pairing_sub_inner_reduce hδ h hx]
  refine integral_nonneg fun a => sub_nonneg.2 ?_
  generalize y.step a = S
  have key := integral_le_of_halving (F := fun b a => (a - b) * pairing ((R / (a - b)) • δ) (indicator S) (slice x b a))
    (m := fun t => size (R • δ) * val (E.reduce h S ⊓ E.reduce h (x.step t)))
    (fun _ _ le => mul_le_mul_of_nonneg_left (val_mono (inf_le_inf_left _ (reduce_mono h (x.antitone_step le))))
      (size_pos h).le)
    (fun b a lt => by
      have gap := sub_pos.2 lt
      have := pairing_slice_halving (smul_nonneg (a := R / ((a - b) / 2)) (by positivity) hδ) (indicator S) x
        (b := b) (c := (a + b) / 2) (a := a) (by linarith) (by linarith)
      rw [smul_smul, show 2⁻¹ * (R / ((a - b) / 2)) = R / (a - b) by field_simp] at this
      rw [show (a + b) / 2 - b = (a - b) / 2 by ring, show a - (a + b) / 2 = (a - b) / 2 by ring]
      linarith [mul_le_mul_of_nonneg_left this gap.le])
    (fun b a lt => by
      have gap := sub_pos.2 lt
      obtain ⟨r, e⟩ : ∃ r : ℝ≥0, r = a - b := ⟨⟨_, gap.le⟩, rfl⟩
      have hη := smul_nonneg (div_pos hR gap).le hδ
      have := pairing_mono_right hη (indicator_mono (bot_le (a := S))) (slice_mem_Icc x e).1
      rw [pairing_smul_right hη, smul_smul, e, mul_div_cancel₀ _ gap.ne', pairing_indicator_reduce h] at this
      exact mul_le_mul_of_nonneg_left this gap.le)
    (lt_add_of_pos_right b hR)
  rw [add_sub_cancel_left, div_self hR.ne', one_smul, slice, inf_eq_left.2 le, sup_eq_left.2 ge,
    pairing_translate_right hδ, mean_indicator, intervalIntegral.integral_const_mul, size_smul, mul_assoc] at key
  rw [inner_indicator_eq_lovasz_val_inf, lovasz_eq_intervalIntegral (lipschitzWith_val_inf _) (x := x.map (E.reduce h))
    (le_add_of_nonneg_right hR.le (a := b)) (const_le_iff.2 fun t ht => by simp [step_map, const_le_iff.1 ge t ht])
    (le_const_iff.2 fun t ht => by simp [step_map, le_const_iff.1 le t ht])]
  simp only [inf_top_eq, inf_bot_eq, Red.val_bot, sub_zero, val_reduce, step_map]
  linarith [le_of_mul_le_mul_left key hR]

theorem defect_le_dist_reduce_sq (hδ : 0 ≤ δ) (h : 0 < R • δ) (ge : const b ≤ x) (le : x ≤ const (b + R))
    (y : RealFiltration E.Sub) :
    2 * defect δ y x ≤ size δ * dist (y.map (E.reduce h)) (x.map (E.reduce h)) ^ 2 := by
  rw [EuclideanCone.dist_sq_eq, RealFiltration.norm_map, RealFiltration.norm_map, defect]
  linarith [inner_reduce_le_pairing hδ h ge le y]

end FontaineMazurTheory

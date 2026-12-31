import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Cell
import GaussianModel.SteinbergRankThree.Coordinates.Counts.Mass
import GaussianModel.SteinbergRankThree.Lamination.Dimension.Jets.Main

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam MeasureTheory
open scoped NNReal Pointwise

section
variable {K : Lin} [Tensor K] [ValuedField K] {M ι : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] (A : Submodule (Bop K)ᵐᵒᵖ M)

theorem dim_quot_iInf_le_sum [Fintype ι] (B : ι → Submodule (Bop K)ᵐᵒᵖ M) : dim (A.map (⨅ j, B j).mkQ) ≤ ∑ j, dim (A.map (B j).mkQ) :=
  (dim_map_le_dim_map (g := .pi fun j => (B j).mkQ) (by simp [funext_iff])).trans <|
    (dim_mono (Submodule.map_le_iff_le_comap.2 fun x m j _ => ⟨x, m, rfl⟩)).trans (dim_pi fun j => A.map (B j).mkQ).le

end

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Cuts K AffineLeaf AffineTransversal} {Z Z' : Set G} {z : Hs} {η η' : ℝ}
  {A A' : Addr → ℝ}

structure IsRough (A : Addr → ℝ) : Prop where
  measurable : Measurable A
  le : ∃ c, ∀ u, A u ≤ c
  compact : ∃ C, IsCompact C ∧ ∀ u ∉ C, A u ≤ 0

theorem _root_.SteinbergRankThree.Coordinates.IsThickness.isRough (h : IsThickness A) : IsRough A :=
  ⟨h.continuous.measurable, h.exists_le.imp fun _ => And.right, h.compact⟩

theorem IsRough.of_le (h : IsRough A') (a : Measurable A) (k : ∀ u, A u ≤ max (A' u) 0) : IsRough A :=
  ⟨a, h.le.elim fun c l => ⟨max c 0, fun u => by grw [k, l]⟩, h.compact.imp fun _ ⟨c, l⟩ => ⟨c, fun u n => (k u).trans (max_le (l u n) le_rfl)⟩⟩

theorem IsRough.integrable_cube (h : IsRough A) : Integrable fun u => max (A u) 0 ^ 3 / 6 := by
  obtain ⟨a, ⟨c, l⟩, C, k, o⟩ := h
  refine (Measure.integrableOn_of_bounded (M := max c 0 ^ 3 / 6) k.measure_ne_top (Measurable.aestronglyMeasurable (by fun_prop))
    (.of_forall fun u => ?_)).integrable_of_forall_notMem_eq_zero fun u n => by simp [o u n]
  rw [Real.norm_of_nonneg (by positivity)]; gcongr; exact l u

theorem cellUnit_nonneg : 0 ≤ cellUnit L Z η := by have := L.unit_pos; have := density_pos; unfold cellUnit; positivity

def leafRank (Z : Set G) (η : ℝ) (A : Addr → ℝ) (x : AffineTransversal) : ℝ := Z.indicator (fun _ => η ^ 2 / 2) x.1 * (max (A (-x.2)) 0 ^ 3 / 6)

theorem leafRank_nonneg (x) : 0 ≤ leafRank Z η A x := mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _) (by positivity)

theorem leafRank_le (l : Z ⊆ Z') (p : 0 ≤ η) (e : η ≤ η') (k : ∀ u, A u ≤ max (A' u) 0) (x) : leafRank Z η A x ≤ leafRank Z' η' A' x := by
  by_cases h : x.1 ∈ Z
  · simp only [leafRank, Set.indicator_of_mem h, Set.indicator_of_mem (l h)]; gcongr ?_ ^ 2 / 2 * (?_ ^ 3 / 6); exact max_le (k _) le_sup_right
  · exact le_trans (by simp [leafRank, h]) (leafRank_nonneg x)

theorem integral_leafRank (m : MeasurableSet Z) : L.unit * ∫ x, leafRank Z η A x = cellUnit L Z η * mass A := by
  have := density_pos
  rw [show ∫ x, leafRank Z η A x = _ from integral_prod_mul _ fun u => max (A (-u)) 0 ^ 3 / 6, integral_indicator_const _ m,
    integral_neg_eq_self fun u => max (A u) 0 ^ 3 / 6, cellUnit, mass, smul_eq_mul]
  field_simp

theorem integrable_leafRank (m : MeasurableSet Z) (f : volume Z ≠ ⊤) (a : IsRough A) (η) : Integrable (leafRank Z η A) :=
  ((integrableOn_const (C := η ^ 2 / 2) f).integrable_indicator m).mul_prod a.integrable_cube.comp_neg

instance (L : Cuts K AffineLeaf AffineTransversal) : IsFiniteMeasure (volume.restrict L.window) :=
  isFiniteMeasure_restrict.2 (measure_ne_top_of_subset subset_closure L.bounded.measure_ne_top)

theorem dim_quot_step (m : MeasurableSet Z) (p : 0 ≤ η) (a : Measurable A) {F : Finset ℝ} (q : ∀ r ∈ F, 0 ≤ r) (h : ∀ u, A u ∈ F) :
    dim (Submodule.map (cell L Z z η A).mkQ ⊤) = .ofReal (L.unit * ∫ x in L.window, leafRank Z η A x) := by
  have k := measurableSet_layer m a
  have e : LinearMap.range (∑ r ∈ F, box L (Z ×ˢ {u | A (-u) = r}) z η r) = ⨆ r : F, LinearMap.range (box L (Z ×ˢ {u | A (-u) = r}) z η r) := by
    refine le_antisymm ?_ (iSup_le fun r => ?_) <;> rintro _ ⟨s, rfl⟩
    · rw [LinearMap.sum_apply]; exact sum_mem fun r i => Submodule.mem_iSup_of_mem ⟨r, i⟩ ⟨s, rfl⟩
    refine ⟨L.only (Z ×ˢ {u | A (-u) = r}) s, ?_⟩
    simp only [LinearMap.sum_apply, box_only (k _) (k _)]
    rw [Finset.sum_eq_single_of_mem _ r.2 fun _ _ n => by rw [layer_inter_layer n]; simp [box], Set.inter_self]
  have i (x) : leafRank Z η A x = ∑ r : F, (Z ×ˢ {u | A (-u) = r}).indicator (fun _ => η ^ 2 / 2 * (r.1 ^ 3 / 6)) x := by
    rw [Fintype.sum_eq_single ⟨_, h (-x.2)⟩ fun r n => Set.indicator_of_notMem (fun i => n (Subtype.ext i.2.symm)) _]
    by_cases i : x.1 ∈ Z <;> simp [leafRank, i, q _ (h _)]
  rw [cell_eq_ker m a fun u _ => h u, dim_map_ker, Submodule.map_top, e]
  refine (L.dim_iSup_range (fun r : F => k r) (fun _ _ n => Set.disjoint_iff_inter_eq_empty.2 (layer_inter_layer (Subtype.val_injective.ne n)))
    fun r => isProjection_boxPoly p (q _ r.2) z).trans (congrArg _ ?_)
  rw [funext i, integral_finsetSum _ fun _ _ => (integrable_const _).indicator (k _), Finset.mul_sum]
  simp only [integral_indicator_const _ (k _), measureReal_restrict_apply (k _), smul_eq_mul, mul_assoc]

theorem dim_quot_cell_eq (m : MeasurableSet Z) (p : 0 ≤ η) (a : IsRough A) :
    dim (Submodule.map (cell L Z z η A).mkQ ⊤) = .ofReal (L.unit * ∫ x in L.window, leafRank Z η A x) := by
  obtain ⟨a, ⟨c, l⟩, -⟩ := a
  let B (k n : ℕ) (u) : ℝ := (⌊max (A u) 0 * n⌋₊ + k) / n
  have b (k n) : Measurable (B k n) := by fun_prop
  have lo (n u) : B 0 n u ≤ max (A u) 0 := div_le_of_le_mul₀ n.cast_nonneg le_sup_right (by simpa using Nat.floor_le (by positivity))
  have t (k) : Tendsto (fun n => dim (Submodule.map (cell L Z z η (B k n)).mkQ ⊤)) atTop (𝓝 (.ofReal (L.unit * ∫ x in L.window, leafRank Z η A x))) := by
    refine Tendsto.congr (fun n => (dim_quot_step m p (b k n) (F := (Finset.Iic ⌊max c 0 * n⌋₊).image fun j : ℕ => (j + k : ℝ) / n)
      (Finset.forall_mem_image.2 fun _ _ => by positivity) fun u => Finset.mem_image_of_mem _ (Finset.mem_Iic.2 (by grw [l]))).symm) <|
      ENNReal.tendsto_ofReal <| .const_mul _ <| tendsto_integral_of_dominated_convergence (fun _ => η ^ 2 / 2 * (max (max c 0 + k) 0 ^ 3 / 6))
        (fun n => (((measurable_const.indicator m).comp measurable_fst).mul (by fun_prop)).aestronglyMeasurable) (integrable_const _)
        (fun n => .of_forall fun x => ?_) (.of_forall fun x => .const_mul _ (.div_const (.pow ?_ _) _))
    · rw [Real.norm_of_nonneg (leafRank_nonneg x)]
      refine (leafRank_le (A' := fun _ => max c 0 + k) Z.subset_univ p le_rfl (fun u => le_sup_of_le_left ?_) x).trans (by simp [leafRank])
      exact (add_div ..).trans_le (add_le_add (by simpa [B] using (lo n u).trans (max_le_max_right 0 (l u)))
        (mul_le_of_le_one_right k.cast_nonneg n.cast_inv_le_one))
    · simpa [B, add_div] using (((tendsto_nat_floor_mul_div_atTop (le_max_right (A (-x.2)) 0)).comp tendsto_natCast_atTop_atTop).add
        (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))).max (tendsto_const_nhds (x := (0 : ℝ)))
  refine le_antisymm (ge_of_tendsto (t 1) ((eventually_gt_atTop 0).mono fun n q => dim_quot_anti _ (cell_anti m m a (b ..) le_rfl le_rfl fun u => ?_)))
    (le_of_tendsto' (t 0) fun n => dim_quot_anti _ (cell_anti m m (b ..) a le_rfl le_rfl (lo n)))
  exact le_sup_of_le_left ((le_max_left _ 0).trans ((le_div_iff₀ (Nat.cast_pos.2 q)).2 (by simpa using (Nat.lt_floor_add_one _).le)))

theorem dim_quot_cell_le (m : MeasurableSet Z) (f : volume Z ≠ ⊤) (a : IsRough A) (𝒯 : L.Sub) :
    dim (𝒯.map (cell L Z z η A).mkQ) ≤ .ofReal (cellUnit L Z η * mass A) := by
  obtain p | p := le_total η 0
  · exact le_of_eq_of_le (Almost.of_le (by simp [cell_of_nonpos p])) zero_le
  grw [dim_mono (Submodule.map_mono le_top), dim_quot_cell_eq m p a, ← integral_leafRank m]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_leafRank m f a η) (.of_forall leafRank_nonneg)) L.unit_pos.le)

theorem dim_quot_cell_ne_top (m : MeasurableSet Z) (a : IsRough A) (𝒯 : L.Sub) : dim (𝒯.map (cell L Z z η A).mkQ) ≠ ⊤ :=
  dim_ne_top_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((dim_quot_anti _ (cell_anti m m a.1 a.1 le_rfl (le_abs_self η) (by simp))).trans_eq
    (dim_quot_cell_eq m (abs_nonneg η) a))) (Submodule.map_mono le_top)

variable {J : Type} {A A' : J → Addr → ℝ} {𝒯 𝒯' : L.Sub} {Y : J → K.Sub Unit}

theorem dim_conditions_ne_top [Finite J] (m : MeasurableSet Z) (a : ∀ j, IsRough (A j)) (𝒯 : L.Sub) (Y : J → K.Sub Unit) :
    dim (𝒯.map (⨅ j, cell L Z z η (A j) ⊔ valued L (Y j)).mkQ) ≠ ⊤ :=
  have := Fintype.ofFinite J
  ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun j _ => ne_top_of_le_ne_top (dim_quot_cell_ne_top m (a j) 𝒯) (dim_quot_anti _ le_sup_left))
    (dim_quot_iInf_le_sum ..)

end SteinbergRankThree.Coordinates.Theta

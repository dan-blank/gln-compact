import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles

noncomputable section
namespace AutomorphicGLn.Family.IwasawaMeasure
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Function
open scoped ENNReal NNReal Pointwise

section
variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X]
  {m : Measure X} [SigmaFinite m]

theorem measurePreserving_update (a : ι) {f : (ι → X) → X} (hf : Measurable f) (dep : ∀ x y, f (update x a y) = f x)
    (inv : ∀ x, m.map (· + f x) = m) :
    MeasurePreserving (fun x => update x a (x a + f x)) (.pi fun _ => m) (.pi fun _ => m) := by
  have hm : Measurable fun x : ι → X => update x a (x a + f x) :=
    measurable_update'.comp (measurable_id.prodMk ((measurable_pi_apply a).add hf))
  refine ⟨hm, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF hm]
  refine lintegral_eq_of_lmarginal_eq {a} (hF.comp hm) hF ?_
  ext x
  simp only [lmarginal_singleton, update_idem, update_self, dep]
  conv_rhs => rw [← inv x]
  exact (lintegral_map (hF.comp (measurable_update x)) (measurable_add_const _)).symm

theorem measurePreserving_triangular (rank : ι → ℤ) {f : ι → (ι → X) → X} (hf : ∀ i, Measurable (f i))
    (dep : ∀ i x y, (∀ j, rank j < rank i → x j = y j) → f i x = f i y) (inv : ∀ i x, m.map (· + f i x) = m) :
    MeasurePreserving (fun x i => x i + f i x) (.pi fun _ => m) (.pi fun _ => m) := by
  suffices ∀ s : Finset ι, MeasurePreserving (fun x i => if i ∈ s then x i + f i x else x i)
      (.pi fun _ => m) (.pi fun _ => m) by simpa using this .univ
  intro s
  induction s using Finset.induction_on_max_value rank with
  | empty => simp only [Finset.notMem_empty, ite_false]; exact .id _
  | insert a s ha max ih =>
    have key (i) (hi : rank i ≤ rank a) (x y) : f i (update x a y) = f i x :=
      dep _ _ _ fun j hj => update_of_ne (by rintro rfl; omega) _ _
    convert ih.comp (measurePreserving_update a (hf a) (key a le_rfl) (inv a)) using 1
    ext x i
    by_cases e : i = a
    · simp [e, ha]
    · by_cases hi : i ∈ s
      · simp [e, hi, key i (max i hi)]
      · simp [e, hi]

omit [DecidableEq ι] [AddCommGroup X] [MeasurableAdd₂ X] in
theorem map_pi_smul {f : ι → X → X} (hf : ∀ i, Measurable (f i)) {c : ι → ℝ≥0} (h : ∀ i, m.map (f i) = c i • m) :
    (Measure.pi fun _ => m).map (fun x i => f i (x i)) = (∏ i, c i) • Measure.pi fun _ => m := by
  have _ (i) : SigmaFinite (m.map (f i)) := by rw [h]; infer_instance
  rw [Measure.pi_map_pi fun i => (hf i).aemeasurable]
  refine Measure.pi_eq fun s _ => ?_
  simp only [h, Measure.coe_nnreal_smul_apply, Measure.pi_pi, Finset.prod_mul_distrib]
  push_cast
  rfl

end

variable {k : Type} [Field k] [NumberField k] {A : NonUnitalSubring (Adele k)} {m : Measure (Adele k)}
  {t t' : (Adele k)ˣ} {c c' : ℝ}

structure IsAddHaar (A : NonUnitalSubring (Adele k)) (m : Measure (Adele k)) : Prop where
  closed : IsClosed (A : Set (Adele k))
  ne_zero : m ≠ 0
  mem : ∀ᵐ x ∂m, x ∈ A
  finite : IsFiniteMeasureOnCompacts m
  invariant : ∀ a ∈ A, m.map (· + a) = m

theorem isAddHaar_map {R : Type} [AddCommGroup R] [TopologicalSpace R] [IsTopologicalAddGroup R] [MeasurableSpace R]
    [BorelSpace R] (ν : Measure R) [ν.IsAddHaarMeasure] (f : R →+ Adele k) (hf : Topology.IsClosedEmbedding f)
    (h : Set.range f = A) : IsAddHaar A (ν.map f) := by
  have hm := hf.continuous.measurable
  have cl : IsClosed (A : Set (Adele k)) := h ▸ hf.isClosed_range
  refine ⟨cl, (Measure.map_ne_zero_iff hm.aemeasurable).2 (NeZero.ne _), ?_, ⟨fun C hC => ?_⟩, fun a ha => ?_⟩
  · exact (ae_map_iff hm.aemeasurable cl.measurableSet).2 (.of_forall fun x => h.subset ⟨x, rfl⟩)
  · rw [Measure.map_apply hm hC.measurableSet]
    exact (hf.isCompact_preimage hC).measure_lt_top
  · obtain ⟨b, rfl⟩ := h.superset ha
    conv_rhs => rw [← map_add_right_eq_self ν b]
    rw [Measure.map_map (measurable_add_const _) hm, Measure.map_map hm (measurable_add_const _)]
    simp [comp_def]

theorem exists_isAddHaar (h : IsClosed (A : Set (Adele k))) : ∃ m, IsAddHaar A m := by
  have : LocallyCompactSpace A.toAddSubgroup := h.locallyCompactSpace
  exact ⟨_, isAddHaar_map Measure.addHaar A.toAddSubgroup.subtype h.isClosedEmbedding_subtypeVal Subtype.range_coe⟩

theorem isAddHaar_top : IsAddHaar ⊤ (volume : Measure (Adele k)) :=
  ⟨isClosed_univ, NeZero.ne _, by simp, inferInstance, fun a _ => map_add_right_eq_self _ a⟩

variable (k) in
def realMeasure : Measure (Adele k) := (volume : Measure (realAdeles k)).map Subtype.val

theorem isAddHaar_real : IsAddHaar (realAdeles k).toNonUnitalSubring (realMeasure k) :=
  isAddHaar_map volume (realAdeles k).subtype.toAddMonoidHom isClosed_realAdeles.isClosedEmbedding_subtypeVal
    Subtype.range_coe

def Scales (m : Measure (Adele k)) (t : (Adele k)ˣ) (c : ℝ) : Prop := 0 < c ∧ m.map (· * t.1) = ENNReal.ofReal c⁻¹ • m

theorem Scales.one : Scales m 1 1 := ⟨one_pos, by simp⟩

theorem map_mul_mul (m : Measure (Adele k)) (a b : Adele k) : m.map (· * (a * b)) = (m.map (· * a)).map (· * b) := by
  rw [Measure.map_map (measurable_mul_const _) (measurable_mul_const _)]
  simp [comp_def, mul_assoc]

theorem Scales.mul (h : Scales m t c) (h' : Scales m t' c') : Scales m (t * t') (c * c') := by
  refine ⟨mul_pos h.1 h'.1, ?_⟩
  rw [Units.val_mul, map_mul_mul, h.2, Measure.map_smul, h'.2, smul_smul, mul_inv, ENNReal.ofReal_mul (inv_pos.2 h.1).le]
  all_goals fun_prop

theorem Scales.inv (h : Scales m t c) : Scales m t⁻¹ c⁻¹ := by
  refine ⟨inv_pos.2 h.1, ?_⟩
  have e : m = ENNReal.ofReal c⁻¹ • m.map (· * t⁻¹.1) := by
    rw [← Measure.map_smul, ← h.2, ← map_mul_mul]
    · simp
    all_goals fun_prop
  conv_rhs => rw [e, smul_smul, inv_inv, ← ENNReal.ofReal_mul h.1.le, mul_inv_cancel₀ h.1.ne']
  simp

theorem scales_volume [IsImaginaryQuadratic k] (t : (Adele k)ˣ) : Scales volume t (ideleNorm t.1) :=
  ⟨ideleNorm_pos t, map_mul_volume t⟩

theorem scales_real [IsImaginaryQuadratic k] (h : t.1 ∈ realAdeles k) : Scales (realMeasure k) t √(ideleNorm t.1) := by
  refine ⟨Real.sqrt_pos.2 (ideleNorm_pos t), ?_⟩
  have e := map_mul_volume_real
    (⟨⟨_, h⟩, ⟨_, inv_mem_realAdeles h⟩, Subtype.ext t.mul_inv, Subtype.ext t.inv_mul⟩ : (realAdeles k)ˣ)
  have hv : Measurable (Subtype.val : realAdeles k → _) := measurable_subtype_coe
  rw [realMeasure, ← Measure.map_smul, ← e, Measure.map_map (measurable_mul_const _) hv,
    Measure.map_map hv (measurable_mul_const _)]
  · rfl
  all_goals exact hv.aemeasurable

end AutomorphicGLn.Family.IwasawaMeasure

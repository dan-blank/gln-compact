import GaussianModel.Ramanujan.Automorphic.BoundedForms.Convolution

noncomputable section
namespace RamanujanBound.Cusp.Bounded
open NumberField MeasureTheory Measure GaussianFoundations.Ideles RamanujanBound.Statement Matrix Topology Filter Function

theorem ae_zero_of_forall_integral_smul_eq_zero {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} {φ : X → ℂ} (i : LocallyIntegrable φ μ) {U : Set X} (o : IsClopen U)
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → (∀ x ∉ U, f x = 0) → ∫ x, f x • φ x ∂μ = 0) : φ =ᵐ[μ.restrict U] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' (i.mono_measure restrict_le_self) fun C c => ?_
  rw [restrict_restrict c.measurableSet]
  replace c := c.inter_right o.1
  obtain ⟨f, e, z, k, r⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ c c.isClosed.isGδ o.compl.1
    (Set.disjoint_compl_right_iff_subset.2 Set.inter_subset_right)
  rw [← integral_indicator c.measurableSet]
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (F := fun m x => (f x ^ m * f x) • φ x) _
    (fun m => ((f.continuous.pow m).mul f.continuous).aestronglyMeasurable.smul i.aestronglyMeasurable)
    (i.integrable_smul_left_of_hasCompactSupport f.continuous k).norm (fun m => .of_forall fun x => ?_) (.of_forall fun x => ?_))
    (tendsto_const_nhds.congr fun m => (h (fun x => f x ^ m * f x) (by fun_prop) k.mul_left fun x m => by simp [z m]).symm)
  · rw [mul_smul, norm_smul_of_nonneg (pow_nonneg (r x).1 m)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (r x).1 (r x).2)
  · obtain l | l := (r x).2.eq_or_lt
    · simp [e, l]
    · simpa [e, l.ne] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r x).1 l).mul_const (f x)).smul_const (φ x)

theorem integral_map_injOn {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    {μ ν} {π : X → Y} (p : MeasurePreserving π μ ν) {D : Set X} (d : ∀ᵐ x ∂μ, x ∈ D) (i : D.InjOn π) (F : Y → ℂ) :
    ∫ y, F y ∂ν = ∫ x, F (π x) ∂μ := by
  obtain ⟨S, d, m, s⟩ := d.exists_measurable_mem
  have := m.standardBorel
  have q := measurePreserving_subtype_coe (μa := μ) m
  rw [restrict_eq_self_of_ae_mem d] at q
  rw [← q.integral_comp (.subtype_coe m), ← (p.comp q).integral_comp ((p.comp q).1.measurableEmbedding (i.mono s).injective)]; rfl

variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {f : GA n E → ℝ} {φ ψ : GA n E → ℂ}

theorem ae_left {P : GA n E → Prop} (h : ∀ᵐ g ∂haar, P g) (a) : ∀ᵐ g ∂haar, P (a * g) :=
  (measurePreserving_mul_left haar a).quasiMeasurePreserving.ae h

theorem conv_congr (e : φ =ᵐ[haar] ψ) : conv f φ = conv f ψ :=
  funext fun g => integral_congr_ae ((ae_left e g).mono fun h e => congrArg (f h • ·) e)

theorem polish_adele : PolishSpace (Adele E) := by
  let := IsTopologicalAddGroup.rightUniformSpace (Adele E)
  have : IsRightUniformAddGroup (Adele E) := ⟨rfl⟩
  have : (_root_.uniformity (Adele E)).IsCountablyGenerated := comap.isCountablyGenerated (𝓝 (0 : Adele E)) _
  have := IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace (G := Adele E)
  infer_instance

variable (n E) in
theorem exists_haar [MeasurableSpace (AdeleClass E)] [BorelSpace (AdeleClass E)] :
    ∃ μ : Measure (Fin n → Fin n → AdeleClass E), μ.IsAddHaarMeasure ∧ ∀ F : _ → ℂ, ∫ x, F x ∂μ = ∫ x, F (fun i j => x i j) ∂box n E := by
  let π := QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 E) E)
  have m : Measurable π := QuotientAddGroup.continuous_mk.measurable
  have := Automorphic.Tate.isAddHaar_map π m (QuotientAddGroup.mk'_surjective _) fun a x =>
    add_comm x _ ▸ QuotientAddGroup.mk_add_of_mem x ⟨a, rfl⟩
  have p := measurePreserving_pi _ _ fun _ : Fin n => measurePreserving_pi _ _ fun _ : Fin n => m.measurePreserving (volume.restrict (domain E))
  have := polish_adele (E := E)
  have : IsClosed (AdeleRing.principalSubgroup (𝓞 E) E : Set (Adele E)) := CompactlyGeneratedSpace.isClosed fun _ c =>
    (((finite_of_isCompact c).image (algebraMap E _)).subset (by rintro _ ⟨⟨a, rfl⟩, m⟩; exact ⟨a, m, rfl⟩)).isClosed
  have := Measure.pi.isAddHaarMeasure fun _ : Fin n => (volume.restrict (domain E)).map π
  refine ⟨.pi fun _ => .pi fun _ => (volume.restrict (domain E)).map π, Measure.pi.isAddHaarMeasure _,
    integral_map_injOn p (D := {x | ∀ i j, x i j ∈ domain E}) ae_mem_domain fun x a y b e => funext₂ fun i j => ?_⟩
  obtain ⟨_, ⟨z, rfl⟩, h⟩ := (QuotientAddGroup.mk'_eq_mk' _).1 (congrFun₂ e i j)
  change x i j + algebraMap E _ z = _ at h
  obtain rfl : z = 0 := (existsUnique_add_mem_domain (x i j)).unique (h ▸ b i j) (by simpa using a i j)
  simpa using h

end RamanujanBound.Cusp.Bounded

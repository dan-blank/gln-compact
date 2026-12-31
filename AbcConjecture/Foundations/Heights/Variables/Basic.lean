module

public import AbcConjecture.Foundations.Heights.Variables.Defs
import AbcConjecture.Foundations.Heights.ProductLaws.BoxLaw

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

namespace AbcFoundations.Heights

theorem loc_measurable {α : Type} [MeasurableSpace α] {f : NameSampleSpace → α} (h : Loc f) : Measurable f := by
  obtain ⟨I, hI⟩ := h
  have : Nonempty α := ⟨f fun _ => 0⟩
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact Measurable.of_discrete.comp (Measurable.of_eval fun n => measurable_pi_apply n.1)

private theorem loc_eval (n : Name) : Loc fun ω : NameSampleSpace => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩

theorem measurable_g (g : GG) : Measurable (g.1 : NameSampleSpace → NameSampleSpace) :=
  Measurable.of_eval fun n => loc_measurable ((loc_eval n).variableMap₅ g⁻¹)

theorem prob_map_group_eq (g : GG) : UniformNameMeasure.map g.1 = UniformNameMeasure := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hl : Loc fun ω : NameSampleSpace => ω ∈ (s : Set Name).pi t :=
    ⟨s, fun ω ω' h => propext (forall₂_congr fun n hn => by rw [h n hn])⟩
  have hm : MeasurableSet ((s : Set Name).pi t) := MeasurableSet.pi s.countable_toSet fun n _ => ht n
  have h : UniformNameMeasure.real (g.1 ⁻¹' (s : Set Name).pi t) = UniformNameMeasure.real ((s : Set Name).pi t) := JetTheory.prob_renameVar g⁻¹ hl
  rw [Measure.map_apply (measurable_g g) hm,
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h]
  exact Measure.infinitePi_pi _ fun n _ => ht n

instance (z : ℝ) : IsProbabilityMeasure (boxLaw z) := ProductLaws.boxLaw_prob z

section TV
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
theorem totalVariation_nonneg (p q : Measure α) : 0 ≤ tv p q := Real.iSup_nonneg fun _ => abs_nonneg _
theorem totalVariation_comm (p q : Measure α) : tv p q = tv q p := by simp only [tv, abs_sub_comm]
@[simp] theorem totalVariation_self (p : Measure α) : tv p p = 0 := by simp [tv]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
theorem abs_sub_le_totalVariation (A : Set α) : |p.real A - q.real A| ≤ tv p q := by
  refine le_ciSup (f := fun A : Set α => |p.real A - q.real A|) ⟨1, ?_⟩ A
  rintro _ ⟨A, rfl⟩
  have h₁ : p.real A ≤ 1 := measureReal_le_one
  have h₂ : q.real A ≤ 1 := measureReal_le_one
  have h₃ : 0 ≤ p.real A := measureReal_nonneg
  have h₄ : 0 ≤ q.real A := measureReal_nonneg
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem totalVariation_triangle : tv p r ≤ tv p q + tv q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le_totalVariation p q A) (abs_sub_le_totalVariation q r A))
theorem totalVariation_map_le (f : α → β) : tv (p.map f) (q.map f) ≤ tv p q := by
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  exact abs_sub_le_totalVariation p q _

private theorem le_add_totalVariation (A : Set α) : p A ≤ q A + ENNReal.ofReal (tv p q) := by
  have h := (abs_sub_le_iff.1 (abs_sub_le_totalVariation p q A)).1
  rw [sub_le_iff_le_add'] at h
  have h₂ := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_add measureReal_nonneg (totalVariation_nonneg p q), ofReal_measureReal, ofReal_measureReal] at h₂

private theorem prod_real_le (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A + (tv p q + tv p' q') := by
  have h₁ : (p.prod p') A ≤ (q.prod p') A + ENNReal.ofReal (tv p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => le_add_totalVariation p q _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₂ : (q.prod p') A ≤ (q.prod q') A + ENNReal.ofReal (tv p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => le_add_totalVariation p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₃ := ENNReal.toReal_mono (by finiteness) (h₁.trans (add_le_add h₂ le_rfl))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (totalVariation_nonneg _ _), ENNReal.toReal_ofReal (totalVariation_nonneg _ _)] at h₃
  simp only [measureReal_def]
  linarith

theorem totalVariation_prod_le [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q'] :
    tv (p.prod p') (q.prod q') ≤ tv p q + tv p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    have e : A = ⋃ y, ((fun x => (x, y)) ⁻¹' A) ×ˢ {y} := by
      ext ⟨x, y⟩
      simp
    rw [e]
    exact MeasurableSet.iUnion fun y => MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
  have h₁ := prod_real_le p q p' q' hA
  have h₂ := prod_real_le q p q' p' hA
  rw [totalVariation_comm q p, totalVariation_comm q' p'] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem totalVariation_pi_le [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : tv (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, tv (μ a) (ν a) := by
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)], tv (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, tv (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ τ _ e ih μ ν _ _
    let : Fintype σ := Fintype.ofEquiv τ e.symm
    have h := totalVariation_map_le (Measure.pi fun a => μ (e a)) (Measure.pi fun a => ν (e a))
      fun x b => x (e.symm.toEmbedding b)
    rw [ProductLaws.pi_map_comp, ProductLaws.pi_map_comp] at h
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h
    exact h.trans ((ih _ _).trans_eq (e.sum_comp fun b => tv (μ b) (ν b)))
  · intro μ ν _ _
    simp [Subsingleton.elim μ ν]
  · intro σ _ ih μ ν _ _
    have e : ∀ ρ : Option σ → Measure α, ρ = fun o => o.elim (ρ none) fun a => ρ (some a) :=
      fun ρ => funext fun o => by cases o <;> rfl
    have h := totalVariation_map_le ((μ none).prod (Measure.pi fun a => μ (some a)))
      ((ν none).prod (Measure.pi fun a => ν (some a))) fun c (o : Option σ) => o.elim c.1 c.2
    rw [ProductLaws.prod_map_optionElim, ProductLaws.prod_map_optionElim, ← e, ← e] at h
    rw [Fintype.sum_option]
    exact h.trans ((totalVariation_prod_le _ _ _ _).trans (add_le_add le_rfl (ih _ _)))

theorem totalVariation_le_prob_ne {f g : NameSampleSpace → α} (hf : Loc f) (hg : Loc g) :
    tv (UniformNameMeasure.map f) (UniformNameMeasure.map g) ≤ UniformNameMeasure.real {ω | f ω ≠ g ω} := by
  have key : ∀ (f g : NameSampleSpace → α) (A : Set α), UniformNameMeasure.real (f ⁻¹' A) ≤ UniformNameMeasure.real (g ⁻¹' A) + UniformNameMeasure.real {ω | f ω ≠ g ω} := by
    intro f g A
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases h : f ω = g ω
    · exact Or.inl (show g ω ∈ A from h ▸ hω)
    · exact Or.inr h
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply (loc_measurable hf) MeasurableSet.of_discrete,
    map_measureReal_apply (loc_measurable hg) MeasurableSet.of_discrete]
  have h₁ := key f g A
  have h₂ := key g f A
  simp only [ne_comm (a := g _)] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
end TV

theorem tuple_measurable {σ : Type} {Z : σ → NameSampleSpace → ℤ} (h : ∀ α, Loc (Z α)) : Measurable fun ω α => Z α ω :=
  Measurable.of_eval fun α => loc_measurable (h α)

theorem tuple_ne_le {σ : Type} [Fintype σ] (Z Z' : σ → NameSampleSpace → ℤ) :
    UniformNameMeasure.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, UniformNameMeasure.real {ω | Z α ω ≠ Z' α ω} := by
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_iUnion_fintype_le _)
  exact Set.mem_iUnion.2 (Function.ne_iff.1 hω)

theorem indepFun_of_indep {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : NameSampleSpace → α} {g : NameSampleSpace → β} (h : Indep f g) :
    ProbabilityTheory.IndepFun f g UniformNameMeasure := by
  have hf := loc_measurable h.1
  have hg := loc_measurable h.2.1
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  refine Measure.ext_of_singleton fun c => ?_
  rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _), ← Set.singleton_prod_singleton,
    measureReal_prod_prod, map_measureReal_apply (hf.prodMk hg) MeasurableSet.of_discrete,
    map_measureReal_apply hf MeasurableSet.of_discrete, map_measureReal_apply hg MeasurableSet.of_discrete]
  exact h.2.2 c.1 c.2

theorem exists_smul_near_totalVariation {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : NameSampleSpace → α} (h : Loc f)
    (h' : Loc f') : ∃ g : GG, UniformNameMeasure.real {ω | variableMap₂ g f ω ≠ f' ω} ≤ tv (UniformNameMeasure.map f) (UniformNameMeasure.map f') := by
  obtain ⟨I, hI⟩ := h.pair h'
  have d : DependsOn f (I : Set Name) := fun _ _ e => congrArg Prod.fst (hI e)
  have d' : DependsOn f' (I : Set Name) := fun _ _ e => congrArg Prod.snd (hI e)
  obtain ⟨g, -, hg⟩ := JetTheory.conj_near d d' (ε := tv (UniformNameMeasure.map f) (UniformNameMeasure.map f')) fun A => by
    have := abs_sub_le_totalVariation (UniformNameMeasure.map f) (UniformNameMeasure.map f') A
    rw [map_measureReal_apply (loc_measurable h) MeasurableSet.of_discrete,
      map_measureReal_apply (loc_measurable h') MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩

namespace Regime
variable {R : Regime} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem tendsto_J : Tendsto R.J (R.U : Filter ℕ) atTop := R.hJ.mono_left R.hU
theorem tendsto_lim {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.lim f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
private theorem tendsto_sz {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.sz z)) ∧ 0 ≤ R.sz z ∧ R.sz z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, tendsto_J.eventually_gt_atTop 0] with i a b hJ
    exact ⟨div_nonneg a hJ.le, (div_le_iff₀ hJ).2 b⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.sz z)) :=
    tendsto_lim (C := c) (hb.mono fun i hi => (abs_of_nonneg hi.1).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb.mono fun _ hi => hi.1), le_of_tendsto ht (hb.mono fun _ hi => hi.2)⟩

private theorem Exp.exists_nonneg {u : IntegerSeq} (h : R.Exp u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [hC, tendsto_J.eventually_ge_atTop 0] with i hi hJ
  exact hi.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) hJ))

theorem Exp.tendsto_log {u : ℕ → ℕ} (h : R.Exp (cst u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.sz fun i => Real.log (u i))) ∧ 0 ≤ R.sz fun i => Real.log (u i) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg
  have hb : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) ≤ C * R.J i := by
    filter_upwards [hC, tendsto_J.eventually_ge_atTop 0] with i hi hJ
    rcases (u i).eq_zero_or_pos with h0 | h0
    · simpa [h0] using mul_nonneg hC0 hJ
    · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
      simpa using hi
  have := tendsto_sz (Eventually.of_forall fun i => Real.log_natCast_nonneg (u i)) hb
  exact ⟨this.1, this.2.1⟩
theorem IsNegligible₂.sum {δ : σ → ℕ → ℝ} (h : ∀ α, R.IsNegligible₂ (δ α)) : R.IsNegligible₂ fun i => ∑ α, δ α i :=
  IsBigO.fun_sum fun α _ => h α
theorem IsNegligible₂.mono' {δ δ' : ℕ → ℝ} (h : R.IsNegligible₂ δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.IsNegligible₂ δ := by
  refine (IsBigO.of_norm_eventuallyLE ?_).trans h
  filter_upwards [h0, hle] with i a b
  exact (Real.norm_of_nonneg a).trans_le b
theorem IsNegligible₂.mono {δ δ' : ℕ → ℝ} (h : R.IsNegligible₂ δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i, δ i ≤ δ' i) : R.IsNegligible₂ δ :=
  h.mono' (Eventually.of_forall h0) (Eventually.of_forall hle)
theorem IsNegligible₂.congr' {δ δ' : ℕ → ℝ} (h : R.IsNegligible₂ δ) (e : ∀ᶠ i in (R.U : Filter ℕ), δ i = δ' i) : R.IsNegligible₂ δ' :=
  IsBigO.congr' h e EventuallyEq.rfl

theorem AlmostEqual.comp {Z Z' : σ → IntVariableSeq} (h : ∀ α, R.AlmostEqual (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.AlmostEqual (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (IsNegligible₂.sum h).mono (fun _ => measureReal_nonneg) fun i =>
    le_trans (measureReal_mono fun _ hω hc => hω (congrArg (f i) hc)) (tuple_ne_le (Z · i) (Z' · i))

theorem Config.negligible_map_config {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => boxLaw (z α i)).map (F i)) := by
  refine IsNegligible₂.mono h.2.2 (fun _ => totalVariation_nonneg _ _) fun i => ?_
  have := totalVariation_map_le (UniformNameMeasure.map fun ω α => Z α i ω) (Measure.pi fun α => boxLaw (z α i)) (F i)
  rwa [Measure.map_map Measurable.of_discrete (tuple_measurable (h.1 · i))] at this

theorem Config.comp {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) (e : τ ↪ σ) : R.Config (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), by
    simpa only [ProductLaws.pi_map_comp, Function.comp_apply] using h.negligible_map_config fun _ x β => x (e β)⟩
end Regime

end AbcFoundations.Heights

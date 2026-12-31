module

public import AbcConjecture.Foundations.Heights.ShearDivision.UniformLaws

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.ShearDivision
open Regime

theorem isBigO_of_nonneg_of_le {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g :=
  (IsBigO.of_bound' (h.mono fun i hi => by
    rw [Real.norm_of_nonneg (h0 i)]; exact hi.trans (le_abs_self _))).trans ha

variable {R : Regime} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem negligible_const_div (C : ℝ) : R.IsNegligible₂ fun i => C / R.J i := by
  simpa only [mul_one_div, IsNegligible₂] using (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C

theorem eventually_J_pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i := tendsto_J.eventually_gt_atTop 0

theorem map_comp {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z : NameSampleSpace → α}
    (l : Loc Z) (f : α → β) : (UniformNameMeasure.map Z).map f = UniformNameMeasure.map fun ω => f (Z ω) :=
  Measure.map_map Measurable.of_discrete (loc_measurable l)

theorem totalVariation_comp_le {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z : NameSampleSpace → α} (l : Loc Z) (f : α → β) (p : Measure α) [IsProbabilityMeasure p] :
    tv (UniformNameMeasure.map fun ω => f (Z ω)) (p.map f) ≤ tv (UniformNameMeasure.map Z) p := by
  rw [← map_comp l]
  exact totalVariation_map_le _ _ _

theorem totalVariation_pi_unit {Z : NameSampleSpace → ℤ} (l : Loc Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    tv (UniformNameMeasure.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ => p) = tv (UniformNameMeasure.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  refine le_antisymm ?_ ?_
  · have h := totalVariation_comp_le l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rwa [e.symm.map_eq] at h
  · have h := totalVariation_comp_le (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rwa [e.map_eq] at h

theorem hasSize_iff {Z : IntVariableSeq} {z} : R.HasSize Z z ↔
    (∀ i, Loc (Z i)) ∧ R.IsSize z ∧ R.IsNegligible₂ fun i => tv (UniformNameMeasure.map (Z i)) (boxLaw (z i)) := by
  constructor
  · rintro ⟨l, hz, h⟩
    exact ⟨l (), hz (), by simpa only [totalVariation_pi_unit (l () _)] using h⟩
  · rintro ⟨l, hz, h⟩
    exact ⟨fun _ => l, fun _ => hz, by simpa only [totalVariation_pi_unit (l _)] using h⟩

def Joint (R : Regime) (Z : IntVariableSeq) (z : ℕ → ℝ) (V : τ → IntVariableSeq) : Prop :=
  R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => (Z i ω, fun β => V β i ω)) ((boxLaw (z i)).prod (UniformNameMeasure.map fun ω β => V β i ω))

theorem joint_of {Z : IntVariableSeq} {z} {V : τ → IntVariableSeq} (h : R.HasSize Z z) (hi : R.NearlyIndependent Z V) : Joint R Z z V := by
  refine isBigO_of_nonneg_of_le (hi.add (hasSize_iff.1 h).2.2) (fun _ => totalVariation_nonneg _ _) (Eventually.of_forall fun i => ?_)
  refine (totalVariation_triangle _ ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map fun ω β => V β i ω)) _).trans (add_le_add le_rfl ?_)
  simpa using totalVariation_prod_le (UniformNameMeasure.map (Z i)) (boxLaw (z i)) (UniformNameMeasure.map fun ω β => V β i ω) (UniformNameMeasure.map fun ω β => V β i ω)

theorem Joint.hasSize_nInd {Z : IntVariableSeq} {z} {V : τ → IntVariableSeq} (h : Joint R Z z V) (l : ∀ i, Loc (Z i))
    (l' : ∀ β i, Loc (V β i)) (hz : R.IsSize z) : R.HasSize Z z ∧ R.NearlyIndependent Z V := by
  have h₁ : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map (Z i)) (boxLaw (z i)) := by
    refine isBigO_of_nonneg_of_le h (fun _ => totalVariation_nonneg _ _) (Eventually.of_forall fun i => ?_)
    have := totalVariation_comp_le ((l i).pair (JetTheory.Loc.pi fun β => l' β i)) Prod.fst
      ((boxLaw (z i)).prod (UniformNameMeasure.map fun ω β => V β i ω))
    rwa [Measure.map_fst_prod, measure_univ, one_smul] at this
  refine ⟨hasSize_iff.2 ⟨l, hz, h₁⟩,
    isBigO_of_nonneg_of_le (IsBigO.add h h₁) (fun _ => totalVariation_nonneg _ _) (Eventually.of_forall fun i => ?_)⟩
  refine (totalVariation_triangle _ ((boxLaw (z i)).prod (UniformNameMeasure.map fun ω β => V β i ω)) _).trans (add_le_add le_rfl ?_)
  rw [totalVariation_comm (UniformNameMeasure.map (Z i))]
  simpa using totalVariation_prod_le (boxLaw (z i)) (UniformNameMeasure.map (Z i)) (UniformNameMeasure.map fun ω β => V β i ω) (UniformNameMeasure.map fun ω β => V β i ω)

section Index
variable {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]

theorem totalVariation_joint_shear_le {Z : NameSampleSpace → ℤ} {V : NameSampleSpace → β} (l : Loc Z) (l' : Loc V) (z : ℝ) (f : β → ℤ) (N : ℝ) :
    tv (UniformNameMeasure.map fun ω => (Z ω + f (V ω), V ω)) ((boxLaw z).prod (UniformNameMeasure.map V)) ≤
      tv (UniformNameMeasure.map fun ω => (Z ω, V ω)) ((boxLaw z).prod (UniformNameMeasure.map V)) +
        (2 * |N| / Real.exp z + UniformNameMeasure.real {ω | N < |(f (V ω) : ℝ)|}) := by
  refine (totalVariation_triangle _ _ _).trans (add_le_add
    (totalVariation_comp_le (l.pair l') (fun c => (c.1 + f c.2, c.2)) ((boxLaw z).prod (UniformNameMeasure.map V))) ?_)
  refine (totalVariation_shear_le (boxLaw z) (boxLaw z) (UniformNameMeasure.map V) (fun v x => x + f v) {v | N < |(f v : ℝ)|}
    (ε := 2 * |N| / Real.exp z) (by positivity) fun v hv => ?_).trans ?_
  · refine (totalVariation_boxLaw_shift_le z (f v)).trans ?_
    have hN : |(f v : ℝ)| ≤ |N| := (not_lt.1 hv).trans (le_abs_self _)
    gcongr
  · rw [map_measureReal_apply (loc_measurable l') MeasurableSet.of_discrete]
    rfl

end Index

end AbcFoundations.Heights.ShearDivision

import GaussianModel.Foundations.Nullstellensatz.Flat.Types
import GaussianModel.Foundations.Nullstellensatz.Spectral.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Spectrum
open Set Filter Topology Galois MeasureTheory GaussianFoundations.Flag
variable {L : Lin} [Sited L] {c c' d : Multiset (Subquot L Unit)} {e e' : Subquot L Unit → ℝ}

variable [Complete L] {W : Set (Stone L)} (S : Subquot L Unit)

theorem exists_law : ∃ ν : Measure (Stone L), ∀ W, MeasurableSet W → ν W = .ofReal (rk (S.top ⊓ stone L W) - rk (S.bot ⊓ stone L W)) := by
  have p W : 0 ≤ rk (S.top ⊓ stone L W) - rk (S.bot ⊓ stone L W) := sub_nonneg.2 (rk_mono (inf_le_inf_right _ S.lt.le))
  refine ⟨.ofMeasurable (fun W _ => .ofReal (rk (S.top ⊓ stone L W) - rk (S.bot ⊓ stone L W))) (by simp) fun W m d => ?_, Measure.ofMeasurable_apply⟩
  have k n : MeasurableSet (⋃ k < n, W k) := .iUnion fun _ => .iUnion fun _ => m _
  have s X : HasSum (fun n => rk (X ⊓ stone L (W n))) (rk (X ⊓ stone L (⋃ n, W n))) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (by simp) _).2 ((((show Continuous fun Z => rk (X ⊓ Z) by fun_prop).tendsto _).comp
      ((stone L).tendsto k (.iUnion m) fun x => ?_)).congr fun n => ?_)
    · by_cases h : ∃ n, x ∈ W n
      · obtain ⟨n, h⟩ := h; exact (eventually_gt_atTop n).mono fun _ l => by simp only [mem_iUnion]; grind
      · exact .of_forall fun _ => by simp only [mem_iUnion]; grind
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, Function.comp_apply, ← (split_stone (m n)).symm.add, inf_assoc, inf_assoc, ← Label.inter _ (k _) (m n), ← Label.inter _ (k _) (m n).compl]
      have (a b) (h : a ≠ b) := disjoint_left.1 (d h)
      refine congrArg₂ _ ?_ ?_ <;> refine congrArg (fun W => rk (X ⊓ stone L W)) (Set.ext fun x => ?_) <;> simp only [mem_inter_iff, mem_iUnion, mem_compl_iff] <;> clear * - this <;> grind
  have := (s S.top).sub (s S.bot)
  exact (congrArg _ this.tsum_eq.symm).trans (ENNReal.ofReal_tsum_of_nonneg (fun _ => p _) this.summable)

def pieceLaw : Measure (Stone L) := (exists_law S).choose

instance : IsFiniteMeasure (pieceLaw S) := ⟨((exists_law S).choose_spec _ .univ).trans_lt ENNReal.ofReal_lt_top⟩

theorem pieceLaw_apply (m : MeasurableSet W) : (pieceLaw S).real W = rk (S.top ⊓ stone L W) - rk (S.bot ⊓ stone L W) :=
  (congrArg _ ((exists_law S).choose_spec W m)).trans (ENNReal.toReal_ofReal (sub_nonneg.2 (rk_mono (inf_le_inf_right _ S.lt.le))))

@[simp] theorem pieceLaw_univ : (pieceLaw S).real univ = S.size := by simp [pieceLaw_apply, Subquot.size]

theorem integrable_stone {f : Stone L → ℝ} (c : Continuous f := by fun_prop) (m : Measurable f := by fun_prop) : Integrable f (pieceLaw S) :=
  let ⟨b, h⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  .of_bound m.aestronglyMeasurable b (.of_forall fun x => h x trivial)

theorem IsLevelFunctionOf.continuous {θ} {y : Flag (L.Sub Unit)} (h : IsLevelFunctionOf θ y) : Continuous θ := by
  have o (Z : centre L) : IsOpen (basic Z) := isOpen_induced ((isOpen_discrete {true}).preimage (continuous_apply (A := fun _ => Bool) Z))
  have no {x : Stone L} {Z Z' t} (a : x ∈ basic Z) (b : x ∈ basic Z') (l : Z.1 ≤ y t) (d : Disjoint Z'.1 (y t)) : False := by
    simpa [show Z' ⊓ Z = ⊥ from Subtype.ext (d.mono_right l).eq_bot] using basic_inf.ge ⟨b, a⟩
  refine continuous_iff_continuousAt.2 fun x => (nhds_basis_Icc_pos _).tendsto_right_iff.2 fun ε p => ?_
  obtain ⟨Z, m, l, d⟩ := h.near x (sub_lt_self _ p) (lt_add_of_pos_right _ p)
  refine eventually_of_mem ((o Z).mem_nhds m) fun z m => ⟨le_of_not_gt fun k => ?_, le_of_not_gt fun k => ?_⟩
  · obtain ⟨_, m', -, d⟩ := h.near z (sub_one_lt _) k; exact no m m' l d
  · obtain ⟨_, m', l, -⟩ := h.near z k (lt_add_one _); exact no m' m l d

theorem IsLevelFunctionOf.integral {θ} {y : Flag (L.Sub Unit)} (h : IsLevelFunctionOf θ y) : ∫ x, θ x ∂pieceLaw S = y.meanOn S.top - y.meanOn S.bot := by
  have : (y.map (induce S.bot S.top)).law = (pieceLaw S).map θ := Measure.ext_of_Ici _ _ fun t => (measureReal_eq_measureReal_iff).1 (by
    rw [law_Ici, map_measureReal_apply h.1 measurableSet_Ici, pieceLaw_apply S (h.1 measurableSet_Ici), h.event, Flag.map_apply, rk_induce S.lt.le]
    simp only [inf_comm])
  rw [← mean_induce S.lt.le, mean, this, integral_map h.1.aemeasurable (by fun_prop)]

end GaussianFoundations.Nullstellensatz.Spectrum

import GaussianModel.SteinbergRankThree.ConstantExtension.Statement
import GaussianModel.SteinbergRankThree.ConstantExtension.DivisorImages.ConditionalExpectation
import GaussianModel.RankTwo.BaseField.RayClass.Existence

noncomputable section
namespace SteinbergRankThree.Constants.Images
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Sheaf Filter Topology MeasureTheory Set
open GaussianFoundations.Ideles (Place pnorm primeClass Onto)
open Maass.Legs hiding Splits

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Y Z : Flow} {N : Cover Θ Z} {A : Y → L.Sub Unit} {F : Type} [Field F]
  [NumberField F] {div : Place F → L.Div} {q : Onto F Y}

def periods (A : Y → L.Sub Unit) (v : L.Place) : Subgroup Y where
  carrier := {u | ∀ y, val v (A (y * u)) = val v (A y)}
  one_mem' := by simp
  mul_mem' a b y := by rw [← mul_assoc, b, a]
  inv_mem' {u} a y := by simpa using (a (y * u⁻¹)).symm

variable (m : ∀ y, N.field (A y))
include m

theorem sets_periods (c : Continuous A) (b : ∀ y, Bdl (A y)) (u) : MeasurableSet[sets N.field] {v | u ∈ periods A v} := by
  obtain ⟨y, d⟩ := TopologicalSpace.exists_dense_seq Y
  convert MeasurableSet.iInter fun n => sets_val_eq (m (y n * u)) (m (y n)) (b _) (b _) using 1
  ext v
  have k : Continuous fun y => val v (A y) := (LipschitzWith.mk_one fun _ _ => (val v).dist_le ..).continuous.comp c
  exact ⟨fun h => mem_iInter.2 fun _ => h _, fun h z => d.induction_on z (isClosed_eq (k.comp (continuous_mul_const u)) k) (mem_iInter.1 h)⟩

theorem divisible_periods {C u} (b : ∀ y, Bdl (A y)) (low : ∀ y, ht (A y) ≤ C * Y.exp y) (act : ∀ w, ∃ z, ∀ y, N.act z (A y) = A (y * w)) (ne : A u ≠ A 1) :
    Divisible N.field {v | u ∈ periods A v} := fun ε e => by
  have d := dist_pos.2 ne
  obtain ⟨r, p, small⟩ := exists_pos_mul_lt (mul_pos e (div_pos d four_pos)) (C * Y.exp u + C)
  let y := Y.real r.log
  let I := sheaf (A (y * u)) ⊔ sheaf (A y)
  have far : dist (A (y * u)) (A y) = dist (A u) (A 1) := (act y).elim fun z h => by rw [← (N.act z).dist_eq (m u) (m 1), h, h, one_mul, Y.real_comm]
  have l : sheafCorank I < sheafCorank I + dist (A u) (A 1) / 4 := by linarith
  refine ⟨_, signed_quantile (Class.sup _ (images_sheaf (m _)) (images_sheaf (m _))) l, measurable_quantile _ _, by simp, (integral_quantile_le l).trans_lt ?_, ?_⟩
  · have h : height I ≤ _ := height_sup_le ..
    have k := add_le_add (low (y * u)) (low y)
    simp only [height_sheaf (b _)] at h
    rw [Y.exp_mul, Y.exp_real, Real.exp_log p] at k
    rw [add_sub_cancel_left, div_lt_iff₀ (by positivity)]; linarith [hiddenDegree_nonneg I]
  · filter_upwards [ae_lt_quantile_iff I, ae_val_eq (b (y * u)) (b y)] with v h k per
    refine (h _ l 0 le_rfl).2 ((k.2 (per y)).ge.trans_lt' ?_)
    have : sheafCorank I = 1 - rk (A (y * u) ⊔ A y) := by simp [sheafCorank_unit, I, b]
    linarith [dist_eq_rk (A (y * u)) (A y), rk_sup_add_inf (A (y * u)) (A y)]

variable [HasCopies L]

theorem likely_discrete (lie : Y.Lie) (c : Continuous A) (inj : ∀ u, A u = A 1 → u = 1) :
    ∀ᶠ x in likely Θ.primes, ∀ u ∈ periods A x.2, |Y.pos u| ≤ 1 → u = 1 := by
  obtain ⟨V, near, lie⟩ := lie
  obtain ⟨O, sub, o, one⟩ := mem_nhds_iff.1 (inter_mem near ((Y.continuous_pos.abs.tendsto 1).eventually_le_const (u := 1 / 2) (by simp)))
  have : ∀ᶠ x in likely Θ.primes, ∀ u ∈ Y.pos ⁻¹' Icc (-1) 1 \ O, val x.2 (A u) ≠ val x.2 (A 1) := by
    refine ((Y.isCompact_preimage_pos isCompact_Icc).diff o).induction_on (by simp) (fun _ _ l h => h.mono fun _ h u k => h u (l k))
      (fun _ _ a b => (a.and b).mono fun _ h u k => k.elim (h.1 u) (h.2 u)) fun u k => ?_
    have d := dist_pos.2 (mt (inj u) fun e => k.2 (e ▸ one))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.tendsto_nhds.1 (c.tendsto u) _ (half_pos d)), ?_⟩
    filter_upwards [(N.unramified (m u) (m 1)).eventually_const_lt (half_lt_self d)] with x h w l e
    rw [← e, dist_comm (val _ _)] at h; exact (((val _).dist_le ..).trans_lt l).not_gt h
  refine this.mono fun x h => ?_
  have k {u} (k : u ∈ periods A x.2 ∧ |Y.pos u| ≤ 1) : u ∈ V ∧ |Y.pos u| ≤ 1 / 2 := sub (by_contra fun n => h u ⟨abs_le.1 k.2, n⟩ (by simpa using k.1 1))
  let S : Subgroup Y := {
    carrier := {u | u ∈ periods A x.2 ∧ |Y.pos u| ≤ 1}
    one_mem' := by simp
    mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [Y.pos_mul]; exact (abs_add_le ..).trans (by linarith [(k a).2, (k b).2])⟩
    inv_mem' := by simp }
  exact fun u a b => (lie S fun _ h => (k h).1).le ⟨a, b⟩

end SteinbergRankThree.Constants.Images

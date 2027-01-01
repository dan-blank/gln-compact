import GaussianModel.QuaternionForms.Threefold.Curve.ChainRule

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Quaternion RightActions
namespace Grad
variable {X Z E F : Type} [MeasurableSpace X] [MeasurableSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {P : X → Z} {μ : Measure X} {ν : Measure Z} {M : X → E} {N : Z → E} {S : Set Z} {r : ℝ}

structure Pushes (P : X → Z) (μ : Measure X) (ν : Measure Z) (S : Set Z) (M : X → E) (N : Z → E) : Prop where
  measurable : Measurable P
  set : MeasurableSet S
  left : IntegrableOn M (P ⁻¹' S) μ
  right : IntegrableOn N S ν
  eq {T} : MeasurableSet T → T ⊆ S → ∫ x in P ⁻¹' T, M x ∂μ = ∫ z in T, N z ∂ν

theorem Pushes.of_generate {C} (g : MeasurableSpace.generateFrom C = ‹MeasurableSpace Z›) (c : IsPiSystem C) (u : univ ∈ C) (p : Measurable P)
    (s : MeasurableSet S) (i : IntegrableOn M (P ⁻¹' S) μ) (j : IntegrableOn N S ν) (e : ∀ T ∈ C, ∫ x in P ⁻¹' (T ∩ S), M x ∂μ = ∫ z in T ∩ S, N z ∂ν) :
    Pushes P μ ν S M N := by
  have R {T} (m : MeasurableSet T) : ∫ x in P ⁻¹' T, M x ∂μ.restrict (P ⁻¹' S) = ∫ z in T, N z ∂ν.restrict S ↔
      ∫ x in P ⁻¹' (T ∩ S), M x ∂μ = ∫ z in T ∩ S, N z ∂ν := by rw [Measure.restrict_restrict m, Measure.restrict_restrict (p m), preimage_inter]
  refine ⟨p, s, i, j, fun {T} m l => inter_eq_left.2 l ▸ (R m).1 ?_⟩
  clear l
  induction T, m using MeasurableSpace.induction_on_inter g.symm c with
  | empty => simp
  | basic T m => exact (R (g.le _ (.basic _ m))).2 (e T m)
  | compl T m h => simpa [setIntegral_compl m j, setIntegral_compl (p m) i, h] using e _ u
  | iUnion T d m h =>
    rw [preimage_iUnion, integral_iUnion m d (Integrable.restrict j), integral_iUnion (fun n => p (m n)) (d.mono fun _ _ => .preimage P)
      (Integrable.restrict i), tsum_congr h]

namespace Pushes
variable (p : Pushes P μ ν S M N)
include p

theorem mono {T} (m : MeasurableSet T) (s : T ⊆ S) : Pushes P μ ν T M N :=
  ⟨p.1, m, p.left.mono_set (preimage_mono s), p.right.mono_set s, fun m t => p.eq m (t.trans s)⟩

theorem apply {c : Z → E →L[ℝ] F} (m : StronglyMeasurable c) (b : ∀ z ∈ S, ‖c z‖ ≤ r) : Pushes P μ ν S (fun x => c (P x) (M x)) fun z => c z (N z) := by
  have B {X : Type} [MeasurableSpace X] {μ : Measure X} {P M} (p : Measurable P) (i : Integrable M μ) {c : Z → E →L[ℝ] F} (m : StronglyMeasurable c) {r}
      (b : ∀ᵐ x ∂μ, ‖c (P x)‖ ≤ r) : Integrable (fun x => c (P x) (M x)) μ :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).integrable_of_bilin_of_bdd_left r (m.comp_measurable p).aestronglyMeasurable b i
  have I {X : Type} [MeasurableSpace X] {μ : Measure X} {P M} (p : Measurable P) (i : Integrable M μ) (c : SimpleFunc Z (E →L[ℝ] F)) :
      Integrable (fun x => c (P x) (M x)) μ := c.exists_forall_norm_le.elim fun r b => B p i c.stronglyMeasurable (.of_forall fun _ => b _)
  have L {X : Type} [MeasurableSpace X] {μ : Measure X} {P M} (p : Measurable P) (i : Integrable M μ) (s : ∀ᵐ x ∂μ, P x ∈ S) :
      Tendsto (fun n => ∫ x, m.approxBounded |r| n (P x) (M x) ∂μ) atTop (𝓝 (∫ x, c (P x) (M x) ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ (fun _ => (I p i _).1) (i.norm.const_mul |r|)
      (fun n => .of_forall fun x => ContinuousLinearMap.le_of_opNorm_le _ (m.norm_approxBounded_le (abs_nonneg r) n _) _) <| s.mono fun x s =>
        (m.tendsto_approxBounded_of_norm_le ((b _ s).trans (le_abs_self r))).eval_const _
  refine ⟨p.1, p.2, B p.1 p.left m (ae_restrict_of_forall_mem (p.1 p.2) fun _ => b _), B measurable_id p.right m (ae_restrict_of_forall_mem p.2 b),
    fun {T} t s => ?_⟩
  have q := p.mono t s
  refine tendsto_nhds_unique (L p.1 q.left (ae_restrict_of_forall_mem (p.1 t) fun _ m => s m))
    ((L measurable_id' q.right (ae_restrict_of_forall_mem t s)).congr fun n => ?_)
  induction m.approxBounded |r| n using SimpleFunc.induction with
  | @const a V v =>
    have e {X : Type} (P : X → Z) (M : X → E) (x) : V.indicator (Function.const Z a) (P x) (M x) = (P ⁻¹' V).indicator (fun x => a (M x)) x := by
      by_cases h : P x ∈ V <;> simp [h]
    have q := q.mono (t.inter v) inter_subset_left
    simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const, Function.const_zero, piecewise_eq_indicator, e P M, e (fun z => z) N, preimage_id']
    rw [setIntegral_indicator v, setIntegral_indicator (p.1 v), ← preimage_inter, a.integral_comp_comm q.left, a.integral_comp_comm q.right,
      q.eq q.2 subset_rfl]
  | @add f g _ a b =>
    exact (integral_add (I measurable_id q.right f) (I measurable_id q.right g)).trans <| congr($a + $b).trans (integral_add (I p.1 q.left f) (I p.1 q.left g)).symm

end Pushes

theorem Pushes.sum {ι : Type} [Fintype ι] {M : ι → X → E} {N : ι → Z → E} (m : Measurable P) (s : MeasurableSet S) (p : ∀ i, Pushes P μ ν S (M i) (N i)) :
    Pushes P μ ν S (∑ i, M i ·) (∑ i, N i ·) :=
  ⟨m, s, integrable_finsetSum _ fun i _ => (p i).left, integrable_finsetSum _ fun i _ => (p i).right, fun t s => by
    rw [integral_finsetSum _ fun i _ => ((p i).mono t s).left, integral_finsetSum _ fun i _ => ((p i).mono t s).right]
    simp only [(p _).eq t s]⟩

end Grad

open Grad

variable {X X' X'' κ κ' : Type} [Fintype κ] [Fintype κ'] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X]
  {H : Set (X → ℝ≥0∞)} [Boxed H] {U K : Set X} [TopologicalSpace X'] [MeasurableSpace X'] [BorelSpace X'] [T2Space X'] [SigmaCompactSpace X']
  {H' : Set (X' → ℝ≥0∞)} [Boxed H'] {U' : Set X'} [TopologicalSpace X''] [MeasurableSpace X''] [BorelSpace X''] [T2Space X''] [SigmaCompactSpace X'']
  {H'' : Set (X'' → ℝ≥0∞)} [Boxed H''] {U'' : Set X''} {Y : Cut H U} {Y' : Cut H' U'} {W : Cut H'' U''} {φ ψ f g w : X → ℝ} {r : ℝ}

theorem Grad.d_eq_of_Ω (G : Y.Gradient) (k : IsCompact K) (s : K ⊆ U) (a : SmoothOn H f K) (b : SmoothOn H g K)
    (e : (Y.Ω (K.indicator 1) f f).re + (Y.Ω (K.indicator 1) g g).re = 2 * (Y.Ω (K.indicator 1) f g).re) : ∀ᵐ x ∂G.μ.restrict K, G.d f x = G.d g x := by
  have d := ((((dens_Ω G k s a a).add (dens_Ω G k s b b)).clm reL).add ((dens_Ω G k s a b).clm ((-2 : ℝ) • reL))).congr
    (q := fun x => ‖G.d f x - G.d g x‖ ^ 2) <| .of_forall fun x => by simp [norm_sub_sq_real]; ring
  simpa [EventuallyEq, sub_eq_zero] using (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) d.integrable).1
    ((d.indicator k.measurableSet subset_rfl).symm.trans (by simp [e]))

theorem Grad.Pushes.test {Z : Type} [MeasurableSpace Z] {P : X → Z} {μ ν S L N} {M : X → ℍ} {u : Z → ℝ} (p : Pushes P μ ν S M N) (d : Dens μ (P ⁻¹' S) L M)
    (m : Measurable u) (b : ∀ z, |u z| ≤ r) (z : Function.support u ⊆ S) : L (fun x => u (P x)) = ∫ z, u z • N z ∂ν := by
  have s : tsupport (fun x => u (P x)) ⊆ P ⁻¹' S := closure_minimal (fun _ m => z m) d.compact.isClosed
  have := (p.apply ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℍ)).continuous.comp_stronglyMeasurable m.stronglyMeasurable)
    fun z _ => (ContinuousLinearMap.opNorm_lsmul_apply_le _).trans (b z)).eq p.2 subset_rfl
  rw [Function.support_subset_iff'] at z
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x n => by simp [z _ n],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x n => by simp [z _ n]] at this
  exact (d.eq ⟨m.comp p.1, ⟨r, fun _ => b _⟩, d.compact.of_isClosed_subset isClosed_closure s⟩ s).trans this

end QuaternionForms.Walls

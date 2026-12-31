import GaussianModel.FormsAsCovers.FibrePowers.Bands.Dense

namespace FormsAsCovers.Graph.Base
open GaussianFoundations Rules Filter Topology MeasureTheory Real FormsAsCovers.Powers.Bands
open GaussianFoundations.Zeros (flowTestFunctions URep Spectrum flowTestFunctions.compact flowTestFunctions.continuous flowTestFunctions.isBdd)
open Complex (I)

variable {L : Lin} [World L] {Z : GaussianFoundations.Flow} {C : Square L Z} [C.Wide] {S : Spectrum Z} {A θ θ' : Z → ℝ} {M ε : ℝ} {V : Submodule ℝ (Z → ℝ)}

variable (C) in
structure IsQuick (θ : Z → ℝ) : Prop extends IsTheta C θ where
  decay (c) : ∃ M, Bound c M θ

theorem IsQuick.slide (h : IsQuick C θ) (x) : IsQuick C (slide x θ) := ⟨h.1.slide x, fun c => (h.2 c).elim fun _ b => ⟨_, b.slide x⟩⟩

theorem IsQuick.smul (h : IsQuick C θ) (p : 0 ≤ M) : IsQuick C (M • θ) := ⟨h.1.smul p, fun c => (h.2 c).elim fun _ b => ⟨_, b.smul M⟩⟩

theorem IsQuick.add (h : IsQuick C θ) (k : IsQuick C θ') : IsQuick C (θ + θ') := ⟨h.1.add k.1, fun c => ⟨_, (h.2 c).choose_spec.add (k.2 c).choose_spec⟩⟩

noncomputable def smear (Φ q : ℝ → ℝ) (θ : Z → ℝ) (z : Z) : ℝ := ∫ t, Φ t * θ (z * Z.real (q t))

noncomputable def stairs (m : ℕ) : SimpleFunc ℝ ℝ := .approxOn id measurable_id .univ 0 trivial m

variable {Φ : ℝ → ℝ} (pos : ∀ t, 0 ≤ Φ t) (int : ∀ c, Integrable fun t => Φ t * exp (c * |t|))
include pos int

theorem matched_simple (h : Matched C θ θ') (q : SimpleFunc ℝ ℝ) : Matched C (smear Φ q θ) (smear Φ q θ') := by
  have i : Integrable Φ := by simpa using int 0
  have e (θ : Z → ℝ) : smear Φ q θ = ∑ x ∈ q.range, ((∫ t, (q ⁻¹' {x}).indicator Φ t) * exp (-x / 2)) • slide (-x) θ := by
    ext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← integral_mul_const]
    rw [← integral_finsetSum _ fun x _ => (i.indicator (q.measurableSet_fiber x)).mul_const _, smear]
    simp [Set.indicator, slide_apply, ← mul_assoc (exp _), ← exp_add, neg_div]
  rw [e, e]
  induction q.range using Finset.cons_induction with
  | empty => exact ⟨.zero, .zero, rfl, rfl⟩
  | cons x s _ ih =>
    have p : 0 ≤ (∫ t, (q ⁻¹' {x}).indicator Φ t) * exp (-x / 2) := mul_nonneg (integral_nonneg (Set.indicator_nonneg fun t _ => pos t)) (exp_pos _).le
    have a := (h.1.slide (-x)).smul p; have b := (h.2.1.slide (-x)).smul p
    rw [Finset.sum_cons, Finset.sum_cons]
    refine ⟨a.add ih.1, b.add ih.2.1, ?_⟩
    simp only [degrees_add a.integrable ih.1.integrable, degrees_add b.integrable ih.2.1.integrable, ih.2.2]
    simp only [slide_eq_shift, mass_smul, comass_smul, mass_shift, comass_shift, h.2.2, and_self]

omit [C.Wide] in
theorem IsQuick.converges (h : IsQuick C θ) : (∀ z, Integrable fun t => Φ t * θ (z * Z.real t)) ∧ Continuous (smear Φ id θ) ∧ Integrable (smear Φ id θ) (both Z) ∧
    Tendsto (fun m => size (smear Φ id θ - smear Φ (stairs m) θ)) atTop (𝓝 0) := by
  obtain ⟨A, a⟩ := h.2 (5 / 2); obtain ⟨B, b⟩ := h.2 (-3 / 2); obtain ⟨_, k⟩ := exists_size_le Z
  have := a.nonneg; have := b.nonneg; have := h.continuous; have i : Integrable Φ := by simpa using int 0
  have g := (k (M := 1) (A := fun z => exp (-2 * |Z.pos z|)) (by fun_prop) (fun z => by simp; grind) fun z => by simp; grind).1
  have le z {t x} (l : |x| ≤ |t| + |t|) : ‖Φ t * θ (z * Z.real x)‖ ≤ Φ t * exp (4 * |t|) * ((A + B) * exp (-2 * |Z.pos z|)) := by
    rw [norm_mul, norm_of_nonneg (pos t), mul_assoc, mul_left_comm (exp _), ← exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (pos t)
    obtain s | s := le_total (Z.pos z) 0
    · refine (a _).trans ?_; gcongr ?_ * exp ?_; linarith; simp; grind
    · refine (b _).trans ?_; gcongr ?_ * exp ?_; linarith; simp; grind
  have le' z {t x} (l : |x| ≤ |t| + |t|) : ‖Φ t * θ (z * Z.real x)‖ ≤ Φ t * exp (4 * |t|) * (A + B) := by
    have := pos t; grw [le z l, exp_le_one_iff.2 (show -2 * |Z.pos z| ≤ 0 by simp), mul_one]
  have meas {q : ℝ → ℝ} (m : Measurable q) z : AEStronglyMeasurable fun t => Φ t * θ (z * Z.real (q t)) :=
    i.1.mul ((show Continuous fun x => θ (z * Z.real x) by fun_prop).measurable.comp m).aestronglyMeasurable
  have cont {q : ℝ → ℝ} (m : Measurable q) (l : ∀ t, |q t| ≤ |t| + |t|) : Continuous (smear Φ q θ) :=
    continuous_of_dominated (meas m) (fun z => .of_forall fun t => le' z (l t)) ((int 4).mul_const _) (.of_forall fun t => by fun_prop)
  have bound {q : ℝ → ℝ} (l : ∀ t, |q t| ≤ |t| + |t|) z : ‖smear Φ q θ z‖ ≤ (∫ t, Φ t * exp (4 * |t|)) * ((A + B) * exp (-2 * |Z.pos z|)) :=
    (norm_integral_le_of_norm_le ((int 4).mul_const _) (.of_forall fun t => le z (l t))).trans_eq (integral_mul_const ..)
  replace g := (g.const_mul (A + B)).const_mul (∫ t, Φ t * exp (4 * |t|))
  have q m t : |stairs m t| ≤ |t| + |t| := SimpleFunc.norm_approxOn_zero_le measurable_id (s := .univ) trivial t m
  have one t : |id t| ≤ |t| + |(t : ℝ)| := by simp
  refine ⟨fun z => ((int 4).mul_const _).mono' (meas measurable_id z) (.of_forall fun t => le' z (one t)), cont measurable_id one,
    g.mono' (cont measurable_id one).aestronglyMeasurable (.of_forall (bound one)), ?_⟩
  rw [← integral_zero Z ℝ (μ := both Z)]
  refine tendsto_integral_of_dominated_convergence _ (fun m => ((cont measurable_id one).sub (cont (stairs m).measurable (q m))).abs.aestronglyMeasurable) (g.add g)
    (fun m => .of_forall fun z => (abs_abs _).trans_le (norm_sub_le_of_le (bound one z) (bound (q m) z))) (.of_forall fun z => ?_)
  have : Tendsto (fun m => smear Φ (stairs m) θ z) atTop (𝓝 (smear Φ id θ z)) := tendsto_integral_of_dominated_convergence _ (fun m => meas (stairs m).measurable z)
    ((int 4).mul_const _) (fun m => .of_forall fun t => le' z (q m t)) (.of_forall fun t =>
      ((show Continuous fun x => Φ t * θ (z * Z.real x) by fun_prop).tendsto _).comp (SimpleFunc.tendsto_approxOn measurable_id (s := .univ) trivial (by simp)))
  simpa using (this.const_sub (smear Φ id θ z)).abs

theorem matched_smear (a : IsQuick C θ) (b : IsQuick C θ') (h : Matched C θ θ') : Matched C (smear Φ id θ) (smear Φ id θ') := by
  have key {θ} (a : IsQuick C θ) : IsTheta C (smear Φ id θ) ∧ Tendsto (fun m => mass (smear Φ (stairs m) θ)) atTop (𝓝 (mass (smear Φ id θ))) ∧
      Tendsto (fun m => comass (smear Φ (stairs m) θ)) atTop (𝓝 (comass (smear Φ id θ))) := by
    obtain ⟨-, c, i, t⟩ := a.converges pos int
    have k m := (matched_simple pos int ⟨a.1, a.1, rfl, rfl⟩ (stairs m)).1
    refine ⟨⟨fun z => integral_nonneg fun t => mul_nonneg (pos t) (a.nonneg _), c, i, fun ε p => ?_⟩, ?_, ?_⟩
    · obtain ⟨m, l⟩ := (t.eventually_le_const (half_pos p)).exists
      obtain ⟨ψ, f, e, d⟩ := (k m).near _ (half_pos p)
      have := size_add_le (i.sub (k m).integrable) ((k m).integrable.sub (integrable_open f.isOpen))
      rw [sub_add_sub_cancel] at this
      exact ⟨ψ, f, by linarith, by linarith⟩
    all_goals
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => abs_sub_le_iff.2 ?_) t)
      have x := mass_le_add_size i (k m).integrable; have y := mass_le_add_size (k m).integrable i
      rw [show size (smear Φ (stairs m) θ - smear Φ id θ) = size (smear Φ id θ - smear Φ (stairs m) θ) by simp [size, abs_sub_comm]] at y
      constructor <;> linarith
  have k m := (matched_simple pos int h (stairs m)).2.2
  exact ⟨(key a).1, (key b).1, tendsto_nhds_unique ((key b).2.1.congr (k · |>.1)) (key a).2.1, tendsto_nhds_unique ((key b).2.2.congr (k · |>.2)) (key a).2.2⟩

end FormsAsCovers.Graph.Base

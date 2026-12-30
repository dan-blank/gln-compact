import Mathlib
import ZilberPink.Modular.Reduction.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z.UltrafilterGermLemmas

open Filter Polynomial Set Topology

noncomputable section

theorem mem_analyticOnUnitIntervalAlgebra {f : OpenUnitInterval → ℂ} :
    f ∈ AnalyticOnUnitIntervalAlgebra ↔ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Ioo 0 1) ∧ ∀ t : OpenUnitInterval, f t = F t := Iff.rfl

def half : OpenUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem An_ne_zero_iff_exists_apply_ne_zero (f : AnalyticOnUnitIntervalAlgebra) : f ≠ 0 ↔ ∃ t : OpenUnitInterval, (f : OpenUnitInterval → ℂ) t ≠ 0 := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h (Subtype.ext (funext h'))
  · rintro ⟨t, ht⟩ rfl
    exact ht rfl

theorem iso_zero {F : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1)) (h : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : ∀ᶠ z in 𝓝[≠] p, F z ≠ 0 := by
  rcases (hF p hp).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exfalso
    obtain ⟨t, ht, hFt⟩ := h
    exact hFt (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hp h0 ht)
  · exact h0

theorem exists_ne_of_ne {f : AnalyticOnUnitIntervalAlgebra} (hf : f ≠ 0) {F : ℝ → ℂ} (hfF : ∀ t : OpenUnitInterval, (f : OpenUnitInterval → ℂ) t = F t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
  obtain ⟨t, ht⟩ := (An_ne_zero_iff_exists_apply_ne_zero f).1 hf
  exact ⟨t, t.2, by rwa [← hfF]⟩

theorem R3a_holds : ZilberPinkModular.Z.R3a := by
  letI : Nontrivial AnalyticOnUnitIntervalAlgebra := ⟨⟨0, 1, fun h => by
      have := congrArg (fun f : AnalyticOnUnitIntervalAlgebra => (f : OpenUnitInterval → ℂ) half) h
      simp at this⟩⟩
  letI : NoZeroDivisors AnalyticOnUnitIntervalAlgebra := ⟨fun {f g} hfg => by
      by_contra hne
      push Not at hne
      obtain ⟨F, hF, hfF⟩ := mem_analyticOnUnitIntervalAlgebra.1 f.2
      obtain ⟨G, hG, hgG⟩ := mem_analyticOnUnitIntervalAlgebra.1 g.2
      have e1 := iso_zero hF (exists_ne_of_ne hne.1 hfF) half.2
      have e2 := iso_zero hG (exists_ne_of_ne hne.2 hgG) half.2
      have e3 : ∀ᶠ z in 𝓝[≠] (half : ℝ), z ∈ Ioo (0 : ℝ) 1 :=
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds half.2)
      obtain ⟨z, hz1, hz2, hz3⟩ := (e1.and (e2.and e3)).exists
      have := congrArg (fun h : AnalyticOnUnitIntervalAlgebra => (h : OpenUnitInterval → ℂ) ⟨z, hz3⟩) hfg
      simp only [Subalgebra.coe_mul, Pi.mul_apply, hfF, hgG, ZeroMemClass.coe_zero, Pi.zero_apply,
        mul_eq_zero] at this
      rcases this with h | h
      exacts [hz1 h, hz2 h]⟩
  exact NoZeroDivisors.to_isDomain _

theorem R3b_holds : ZilberPinkModular.Z.R3b := by
  intro f hf hne
  obtain ⟨F, hF, hfF⟩ := mem_analyticOnUnitIntervalAlgebra.1 hf
  have hF' : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun t => by rw [hfF]; exact h t t.2)
  let Z : Set ℝ := {x | x ∈ Ioo (0 : ℝ) 1 ∧ F x = 0}
  have hZ : DiscreteTopology Z := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    rw [Filter.inf_principal_eq_bot]
    exact (iso_zero hF hF' hx.1).mono fun z hz hzZ => hz hzZ.2
  have hZc : Z.Countable := Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
  refine (hZc.preimage Subtype.val_injective).mono ?_
  intro t ht
  exact ⟨t.2, by rw [← hfF]; exact ht⟩

section Frac

variable {R A K : Type} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Algebra R K] [IsScalarTower R A K]

def fracVal (K : Type) [Field K] [Algebra A K] (d : Derivation R A A) (a b : A) : K :=
  (algebraMap A K (d a) * algebraMap A K b - algebraMap A K a * algebraMap A K (d b)) /
    algebraMap A K b ^ 2

omit [Algebra R K] [IsScalarTower R A K] in
theorem ne_zero_map {b : A} (hb : b ≠ 0) : algebraMap A K b ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hb

omit [Algebra R K] [IsScalarTower R A K] in
theorem fracVal_eq (d : Derivation R A A) {u : K} {a b a' b' : A} (hb : b ≠ 0) (hb' : b' ≠ 0)
    (h : u * algebraMap A K b = algebraMap A K a) (h' : u * algebraMap A K b' = algebraMap A K a') :
    fracVal K d a b = fracVal K d a' b' := by
  have hB := ne_zero_map (K := K) hb
  have hB' := ne_zero_map (K := K) hb'
  have hab : a * b' = a' * b := IsFractionRing.injective A K (by
    rw [map_mul, map_mul, ← h, ← h']; ring)
  have hd := congrArg (algebraMap A K) (congrArg d hab)
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at hd
  unfold fracVal
  rw [div_eq_div_iff (pow_ne_zero 2 hB) (pow_ne_zero 2 hB')]
  rw [← h, ← h'] at hd ⊢
  linear_combination (algebraMap A K b * algebraMap A K b') * hd

def fractionFieldDerivation (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (d : Derivation R A A) (u : K) : K :=
  fracVal K d (IsLocalization.surj (nonZeroDivisors A) u).choose.1
    ((IsLocalization.surj (nonZeroDivisors A) u).choose.2 : A)

omit [Algebra R K] [IsScalarTower R A K] in
theorem fractionFieldDerivation_eq_fracVal (d : Derivation R A A) {u : K} {a b : A} (hb : b ≠ 0)
    (h : u * algebraMap A K b = algebraMap A K a) : fractionFieldDerivation K d u = fracVal K d a b :=
  fracVal_eq d (nonZeroDivisors.ne_zero (IsLocalization.surj (nonZeroDivisors A) u).choose.2.2) hb
    (IsLocalization.surj (nonZeroDivisors A) u).choose_spec h

theorem exists_frac_derivation (d : Derivation R A A) :
    ∃ D : Derivation R K K, (∀ a : A, D (algebraMap A K a) = algebraMap A K (d a)) ∧
      ∀ (u : K) (a b : A), b ≠ 0 → u * algebraMap A K b = algebraMap A K a → D u = fracVal K d a b := by
  refine ⟨{ toFun := fractionFieldDerivation K d
            map_add' := ?_
            map_smul' := ?_
            map_one_eq_zero' := ?_
            leibniz' := ?_ }, ?_, fun u a b hb h => fractionFieldDerivation_eq_fracVal d hb h⟩
  · intro u v
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    obtain ⟨⟨a', b'⟩, hv⟩ := IsLocalization.surj (nonZeroDivisors A) v
    have hb := nonZeroDivisors.ne_zero b.2
    have hb' := nonZeroDivisors.ne_zero b'.2
    have hB := ne_zero_map (K := K) hb
    have hB' := ne_zero_map (K := K) hb'
    have huv : (u + v) * algebraMap A K ((b : A) * b') = algebraMap A K (a * b' + a' * b) := by
      simp only [map_mul, map_add]; rw [← hu, ← hv]; ring
    show fractionFieldDerivation K d (u + v) = fractionFieldDerivation K d u + fractionFieldDerivation K d v
    rw [fractionFieldDerivation_eq_fracVal d (mul_ne_zero hb hb') huv, fractionFieldDerivation_eq_fracVal d hb hu, fractionFieldDerivation_eq_fracVal d hb' hv]
    unfold fracVal
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring
  · intro r u
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    have hb := nonZeroDivisors.ne_zero b.2
    have hB := ne_zero_map (K := K) hb
    have hru : (r • u) * algebraMap A K (b : A) = algebraMap A K (algebraMap R A r * a) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A K, map_mul, ← hu]; ring
    show fractionFieldDerivation K d (r • u) = (RingHom.id R r) • fractionFieldDerivation K d u
    rw [fractionFieldDerivation_eq_fracVal d hb hru, fractionFieldDerivation_eq_fracVal d hb hu, RingHom.id_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply R A K]
    have hdr : d (algebraMap R A r * a) = algebraMap R A r * d a := by
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    unfold fracVal
    rw [hdr]
    simp only [map_mul]
    field_simp
  · show fractionFieldDerivation K d 1 = 0
    rw [fractionFieldDerivation_eq_fracVal d one_ne_zero (by simp : (1 : K) * algebraMap A K 1 = algebraMap A K 1)]
    simp [fracVal]
  · intro u v
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    obtain ⟨⟨a', b'⟩, hv⟩ := IsLocalization.surj (nonZeroDivisors A) v
    have hb := nonZeroDivisors.ne_zero b.2
    have hb' := nonZeroDivisors.ne_zero b'.2
    have hB := ne_zero_map (K := K) hb
    have hB' := ne_zero_map (K := K) hb'
    have huv : (u * v) * algebraMap A K ((b : A) * b') = algebraMap A K (a * a') := by
      rw [map_mul, map_mul, ← hu, ← hv]; ring
    show fractionFieldDerivation K d (u * v) = u • fractionFieldDerivation K d v + v • fractionFieldDerivation K d u
    rw [fractionFieldDerivation_eq_fracVal d (mul_ne_zero hb hb') huv, fractionFieldDerivation_eq_fracVal d hb hu, fractionFieldDerivation_eq_fracVal d hb' hv,
      smul_eq_mul, smul_eq_mul, eq_div_of_mul_eq hB hu, eq_div_of_mul_eq hB' hv]
    unfold fracVal
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring
  · intro a
    show fractionFieldDerivation K d _ = _
    rw [fractionFieldDerivation_eq_fracVal d one_ne_zero (by simp : algebraMap A K a * algebraMap A K 1 = algebraMap A K a)]
    simp [fracVal]

end Frac

theorem extendByZeroToReal_eventuallyEq {f : OpenUnitInterval → ℂ} {F : ℝ → ℂ} (hfF : ∀ t : OpenUnitInterval, f t = F t) (t : OpenUnitInterval) :
    extendByZeroToReal f =ᶠ[𝓝 (t : ℝ)] F := by
  filter_upwards [isOpen_Ioo.mem_nhds t.2] with x hx
  simp only [extendByZeroToReal, dif_pos hx]
  exact hfF ⟨x, hx⟩

theorem dt_eq_deriv {f : OpenUnitInterval → ℂ} {F : ℝ → ℂ} (hfF : ∀ t : OpenUnitInterval, f t = F t) (t : OpenUnitInterval) :
    dt f t = deriv F t := (extendByZeroToReal_eventuallyEq hfF t).deriv_eq

theorem dt_mem_analyticOnUnitIntervalAlgebra {f : OpenUnitInterval → ℂ} (hf : f ∈ AnalyticOnUnitIntervalAlgebra) : dt f ∈ AnalyticOnUnitIntervalAlgebra := by
  obtain ⟨F, hF, hfF⟩ := mem_analyticOnUnitIntervalAlgebra.1 hf
  exact mem_analyticOnUnitIntervalAlgebra.2 ⟨deriv F, hF.deriv, dt_eq_deriv hfF⟩

def dA : Derivation ℂ AnalyticOnUnitIntervalAlgebra AnalyticOnUnitIntervalAlgebra where
  toFun f := ⟨dt f, dt_mem_analyticOnUnitIntervalAlgebra f.2⟩
  map_add' f g := by
    obtain ⟨F, hF, hfF⟩ := mem_analyticOnUnitIntervalAlgebra.1 f.2
    obtain ⟨G, hG, hgG⟩ := mem_analyticOnUnitIntervalAlgebra.1 g.2
    have hfg : ∀ t : OpenUnitInterval, ((f + g : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) t = (F + G) t := fun t => by simp [hfF, hgG]
    apply Subtype.ext
    funext t
    show dt ((f + g : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) t = dt f t + dt g t
    rw [dt_eq_deriv hfg, dt_eq_deriv hfF, dt_eq_deriv hgG,
      deriv_add (hF t t.2).differentiableAt (hG t t.2).differentiableAt]
  map_smul' c f := by
    obtain ⟨F, hF, hfF⟩ := mem_analyticOnUnitIntervalAlgebra.1 f.2
    have hcf : ∀ t : OpenUnitInterval, ((c • f : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) t = (fun x => c * F x) t := fun t => by
      simp [hfF]
    apply Subtype.ext
    funext t
    show dt ((c • f : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) t = c * dt f t
    rw [dt_eq_deriv (F := fun x => c * F x) hcf, dt_eq_deriv hfF, deriv_const_mul c (hF t t.2).differentiableAt]
  map_one_eq_zero' := by
    have h1 : ∀ t : OpenUnitInterval, ((1 : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) t = (fun _ : ℝ => (1 : ℂ)) t := fun t => rfl
    apply Subtype.ext
    funext t
    show dt ((1 : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) t = 0
    rw [dt_eq_deriv (F := fun _ : ℝ => (1 : ℂ)) h1, deriv_const]
  leibniz' f g := by
    obtain ⟨F, hF, hfF⟩ := mem_analyticOnUnitIntervalAlgebra.1 f.2
    obtain ⟨G, hG, hgG⟩ := mem_analyticOnUnitIntervalAlgebra.1 g.2
    have hfg : ∀ t : OpenUnitInterval, ((f * g : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) t = (F * G) t := fun t => by simp [hfF, hgG]
    apply Subtype.ext
    funext t
    show dt ((f * g : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) t = (f : OpenUnitInterval → ℂ) t * dt g t + (g : OpenUnitInterval → ℂ) t * dt f t
    rw [dt_eq_deriv hfg, dt_eq_deriv hfF, dt_eq_deriv hgG,
      deriv_mul (hF t t.2).differentiableAt (hG t t.2).differentiableAt, hfF, hgG]
    ring

theorem coe_dA_eq_dt (f : AnalyticOnUnitIntervalAlgebra) : ((dA f : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) = dt f := rfl

theorem ratio_const {F G : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1))
    (hG : AnalyticOnNhd ℝ G (Ioo 0 1)) (hG0 : ∃ t ∈ Ioo (0 : ℝ) 1, G t ≠ 0)
    (hW : ∀ t ∈ Ioo (0 : ℝ) 1, deriv F t * G t = F t * deriv G t) :
    ∃ c : ℂ, ∀ t ∈ Ioo (0 : ℝ) 1, F t = c * G t := by
  obtain ⟨t0, ht0, hGt0⟩ := hG0
  have hev : ∀ᶠ t in 𝓝 t0, t ∈ Ioo (0 : ℝ) 1 ∧ G t ≠ 0 :=
    (show ∀ᶠ t in 𝓝 t0, t ∈ Ioo (0 : ℝ) 1 from isOpen_Ioo.mem_nhds ht0).and ((hG t0 ht0).continuousAt.eventually_ne hGt0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have heq : EqOn (F / G) (fun _ => F t0 / G t0) (Metric.ball t0 ε) := by
    apply IsOpen.eqOn_of_deriv_eq Metric.isOpen_ball (convex_ball t0 ε).isPreconnected
    · intro t ht
      exact ((hF t (hball t ht).1).differentiableAt.div (hG t (hball t ht).1).differentiableAt
        (hball t ht).2).differentiableWithinAt
    · exact differentiableOn_const _
    · intro t ht
      obtain ⟨h1, h2⟩ := hball t ht
      have hd := ((hF t h1).differentiableAt.hasDerivAt).div ((hG t h1).differentiableAt.hasDerivAt) h2
      rw [hd.deriv, deriv_const, hW t h1, sub_self, zero_div]
    · exact Metric.mem_ball_self hε
    · rfl
  have hH : AnalyticOnNhd ℝ (fun t => F t - F t0 / G t0 * G t) (Ioo 0 1) :=
    hF.sub (analyticOnNhd_const.mul hG)
  have hz : (fun t => F t - F t0 / G t0 * G t) =ᶠ[𝓝 t0] 0 := by
    filter_upwards [Metric.ball_mem_nhds t0 hε] with t ht
    have h1 := heq ht
    have h2 := (hball t ht).2
    simp only [Pi.div_apply] at h1
    rw [div_eq_iff h2] at h1
    simp [← h1]
  refine ⟨F t0 / G t0, fun t ht => ?_⟩
  have := hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo ht0 hz ht
  simpa [sub_eq_zero] using this

theorem R3c_holds : ZilberPinkModular.Z.R3c := by
  intro inst
  obtain ⟨D, hD1, hD2⟩ := exists_frac_derivation (R := ℂ) (A := AnalyticOnUnitIntervalAlgebra) (K := FractionRing AnalyticOnUnitIntervalAlgebra) dA
  refine ⟨D, fun f => ⟨dA f, rfl, hD1 f⟩, ?_⟩
  intro u hu
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors AnalyticOnUnitIntervalAlgebra) u
  have hb : (b : AnalyticOnUnitIntervalAlgebra) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hB := ne_zero_map (K := FractionRing AnalyticOnUnitIntervalAlgebra) hb
  rw [hD2 u a b hb hab] at hu
  have hw : dA a * (b : AnalyticOnUnitIntervalAlgebra) = a * dA b := by
    unfold fracVal at hu
    rw [div_eq_zero_iff, sub_eq_zero] at hu
    rcases hu with hu | hu
    · exact IsFractionRing.injective AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (by rw [map_mul, map_mul]; exact hu)
    · exact absurd ((pow_eq_zero_iff two_ne_zero).1 hu) hB
  obtain ⟨A', hA', haA⟩ := mem_analyticOnUnitIntervalAlgebra.1 a.2
  obtain ⟨B', hB', hbB⟩ := mem_analyticOnUnitIntervalAlgebra.1 (b : AnalyticOnUnitIntervalAlgebra).2
  have hW : ∀ t ∈ Ioo (0 : ℝ) 1, deriv A' t * B' t = A' t * deriv B' t := by
    intro t ht
    have := congrArg (fun g : AnalyticOnUnitIntervalAlgebra => (g : OpenUnitInterval → ℂ) ⟨t, ht⟩) hw
    simp only [Subalgebra.coe_mul, Pi.mul_apply, coe_dA_eq_dt] at this
    rwa [dt_eq_deriv haA, dt_eq_deriv hbB, haA, hbB] at this
  obtain ⟨c, hc⟩ := ratio_const hA' hB' (exists_ne_of_ne hb hbB) hW
  refine ⟨c, ?_⟩
  have hac : a = algebraMap ℂ AnalyticOnUnitIntervalAlgebra c * (b : AnalyticOnUnitIntervalAlgebra) := by
    apply Subtype.ext
    funext t
    simp [haA, hbB, hc t t.2]
  apply mul_right_cancel₀ hB
  rw [hab, hac, map_mul, ← IsScalarTower.algebraMap_apply]

end

end ZilberPinkModular.Z.UltrafilterGermLemmas

import Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
import Functoriality.SmallRank.Statements.ArtinConjecture.FiniteExtensionForm
section
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace ArtinSatoTate
namespace EulerProductHolomorphy

lemma norm_inv_sub_one {y : ℂ} {t : ℝ} (hy : ‖y‖ ≤ t) (ht : t ≤ 1 / 2) :
    ‖(1 - y)⁻¹ - 1‖ ≤ 2 * t := by
  have h1 : 1 / 2 ≤ ‖1 - y‖ := by
    have := norm_sub_norm_le (1 : ℂ) y
    simp only [norm_one] at this
    linarith
  have h0 : (1 - y) ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1
    linarith
  have e : (1 - y)⁻¹ - 1 = y * (1 - y)⁻¹ := by
    field_simp
    ring
  rw [e, norm_mul, norm_inv]
  have h2 : ‖1 - y‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have h3 : 0 ≤ t := (norm_nonneg y).trans hy
  calc ‖y‖ * ‖1 - y‖⁻¹ ≤ t * 2 := by gcongr
    _ = 2 * t := mul_comm _ _

lemma bound (B : Multiset ℂ) {x : ℂ} {t : ℝ} (hx : ‖x‖ ≤ t) (ht : t ≤ 1 / 2)
    (hB : ∀ a ∈ B, ‖a‖ ≤ 1) :
    ‖(B.map fun a => 1 - a * x).prod⁻¹ - 1‖ ≤ (3 ^ B.card - 1) * t := by
  have t0 : 0 ≤ t := (norm_nonneg x).trans hx
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih =>
    have ih' := ih fun b hb => hB b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_inv, Multiset.card_cons, pow_succ]
    have ha : ‖a * x‖ ≤ t := by
      rw [norm_mul]
      calc ‖a‖ * ‖x‖ ≤ 1 * t := by
            gcongr
            exact hB a (Multiset.mem_cons_self a B)
        _ = t := one_mul t
    have hq := norm_inv_sub_one ha ht
    generalize (B.map fun a => 1 - a * x).prod⁻¹ = p at ih'
    generalize (1 - a * x)⁻¹ = q at hq
    have e : q * p - 1 = (p - 1) + (q - 1) * (p - 1) + (q - 1) := by ring
    have hD : (0 : ℝ) ≤ 3 ^ B.card - 1 := by
      have : (1 : ℝ) ≤ 3 ^ B.card := one_le_pow₀ (by norm_num)
      linarith
    generalize (3 : ℝ) ^ B.card = E at ih' hD ⊢
    have hq1 : ‖q - 1‖ ≤ 1 := by linarith
    rw [e]
    calc ‖(p - 1) + (q - 1) * (p - 1) + (q - 1)‖ ≤ ‖p - 1‖ + ‖q - 1‖ * ‖p - 1‖ + ‖q - 1‖ :=
          (norm_add_le _ _).trans (by gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul]))
      _ ≤ (E - 1) * t + 1 * ((E - 1) * t) + 2 * t := by gcongr
      _ ≤ (E * 3 - 1) * t := by nlinarith [mul_nonneg hD t0]

lemma differentiable_prod (B : Multiset ℂ) {n : ℕ} (hn : n ≠ 0) :
    Differentiable ℂ fun s : ℂ => (B.map fun a => 1 - a * (n : ℂ) ^ (-s)).prod := by
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine Differentiable.mul ?_ ih
    exact (differentiable_const _).sub ((differentiable_const _).mul
      (differentiable_neg.const_cpow (Or.inl hc)))

lemma prod_ne_zero (B : Multiset ℂ) {x : ℂ} (hx : ‖x‖ < 1) (hB : ∀ a ∈ B, ‖a‖ ≤ 1) :
    (B.map fun a => 1 - a * x).prod ≠ 0 := by
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨a, ha, e⟩ := Multiset.mem_map.1 h
  have e1 : a * x = 1 := by linear_combination -e
  have e2 : ‖a‖ * ‖x‖ = 1 := by rw [← norm_mul, e1, norm_one]
  have := hB a ha
  nlinarith [norm_nonneg a, norm_nonneg x]

variable {F : Type} [Field F] [NumberField F]

def H (A : Pl F → Multiset ℂ) (v : Pl F) (s : ℂ) : ℂ :=
  ((A v).map fun a => 1 - a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod⁻¹

lemma norm_rpow_le (v : Pl F) {c : ℝ} (hc : 1 < c) :
    (Ideal.absNorm v.asIdeal : ℝ) ^ (-c) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast DirichletSeriesPositivity.two_le_norm F v
  calc (Ideal.absNorm v.asIdeal : ℝ) ^ (-c) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ two_pos h2

lemma norm_x_le (v : Pl F) {c : ℝ} {s : ℂ} (hs : c ≤ s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-c) := by
  have h2 := DirichletSeriesPositivity.two_le_norm F v
  have h2' : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast (by omega : 1 ≤ Ideal.absNorm v.asIdeal)
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  simp only [Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le h2' (by linarith)

lemma summable_u {c : ℝ} (hc : 1 < c) (K : ℝ) :
    Summable fun v : Pl F => K * (Ideal.absNorm v.asIdeal : ℝ) ^ (-c) :=
  ((DirichletSeriesPositivity.ideal_summable F hc).comp_injective (i := fun v : Pl F => v.asIdeal)
    fun _ _ h => HeightOneSpectrum.ext h).mul_left K

lemma differentiableOn_H (A : Pl F → Multiset ℂ) (hA : ∀ v, ∀ a ∈ A v, ‖a‖ ≤ 1) (v : Pl F)
    {c : ℝ} (hc : 1 < c) : DifferentiableOn ℂ (H A v) {s | c < s.re} := by
  have h2 := DirichletSeriesPositivity.two_le_norm F v
  have h1 := (differentiable_prod (A v) (n := Ideal.absNorm v.asIdeal) (by omega)).differentiableOn
    (s := {s : ℂ | c < s.re})
  refine h1.inv fun s hs => prod_ne_zero _ ?_ (hA v)
  have := norm_x_le v (le_of_lt hs)
  have := norm_rpow_le v hc
  linarith

lemma hasProdLocallyUniformlyOn_euler (N : ℕ) (A : Pl F → Multiset ℂ) (hA : ∀ v, (A v).card ≤ N ∧ ∀ a ∈ A v, ‖a‖ ≤ 1)
    {c : ℝ} (hc : 1 < c) :
    HasProdLocallyUniformlyOn (H A) (fun s => ∏' v, H A v s) {s : ℂ | c < s.re} := by
  have hU : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have := Summable.hasProdLocallyUniformlyOn_one_add (f := fun v s => H A v s - 1) hU
    (summable_u (F := F) hc (3 ^ N)) (Eventually.of_forall fun v s hs => ?_)
    fun v => ((differentiableOn_H A (fun v => (hA v).2) v hc).continuousOn).sub continuousOn_const
  · simpa only [add_sub_cancel] using this
  · have h := bound (A v) (norm_x_le v (le_of_lt hs)) (norm_rpow_le v hc) (hA v).2
    refine h.trans ?_
    have : (3 : ℝ) ^ (A v).card ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) (hA v).1
    have h0 : (0 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-c) := by positivity
    gcongr
    linarith

end EulerProductHolomorphy

theorem hol : Hol := by
  intro F _ _ N A f x₀ hA hf hp s hs
  obtain ⟨c, hc, hcs⟩ := exists_between hs
  have hLU := EulerProductHolomorphy.hasProdLocallyUniformlyOn_euler N A hA hc
  have hU : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hP : DifferentiableOn ℂ (fun s => ∏' v, EulerProductHolomorphy.H A v s) {s : ℂ | c < s.re} := by
    refine TendstoLocallyUniformlyOn.differentiableOn
      (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.1 hLU)
      (Eventually.of_forall fun T => ?_) hU
    exact DifferentiableOn.fun_finsetProd fun v _ =>
      EulerProductHolomorphy.differentiableOn_H A (fun v => (hA v).2) v hc
  have key : Set.EqOn (fun s => ∏' v, EulerProductHolomorphy.H A v s) f {s : ℂ | c < s.re} := by
    let y : ℝ := max c x₀ + 1
    have hy1 : c < y := by have := le_max_left c x₀; simp only [y]; linarith
    have hy2 : x₀ < y := by have := le_max_right c x₀; simp only [y]; linarith
    refine (hP.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      (hf.differentiableOn.analyticOnNhd hU) (convex_halfSpace_re_gt c).isPreconnected
      (z₀ := (y : ℂ)) (by simpa using hy1) ?_
    have : {s : ℂ | max c x₀ < s.re} ∈ 𝓝 (y : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
        show max c x₀ < (y : ℂ).re
        rw [Complex.ofReal_re]
        simp only [y]
        linarith)
    filter_upwards [this] with z hz
    exact (hp z ((le_max_right c x₀).trans_lt hz)).tprod_eq
  have h := hLU.hasProd (show s ∈ {s : ℂ | c < s.re} from hcs)
  rw [show (∏' v, EulerProductHolomorphy.H A v s) = f s from key hcs] at h
  exact h

end ArtinSatoTate
end
end

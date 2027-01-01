import Mathlib
import ForMathlib.Compatibility.Statements
section
open Filter Topology Set Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.L
def Poly (f : ℂ → ℂ) : Prop := ∀ a b : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C * (1 + |s.im|) ^ N
def Jen : Prop := ∃ A > (0 : ℝ), ∀ (g h : ℂ → ℂ) (M β σ : ℝ) (r : ℕ), Differentiable ℂ g → Differentiable ℂ h → 3 ≤ M →
  (∀ s ∈ Metric.closedBall (2 : ℂ) 5, ‖g s‖ ≤ M) → 1 ≤ ‖g 2‖ → (∀ s : ℂ, 1 < s.re → g s ≠ 0) →
  (∀ s, g s = (s - β) ^ r * h s) → 3 / 4 ≤ β → β ≤ 1 → 1 < σ → σ ≤ 2 →
  r / (σ - β) ≤ (deriv g σ / g σ).re + A * Real.log M
def PhragmenLindelofBound₂ : Prop := ∀ R : ℕ, 7 ≤ R → ∃ A : ℕ, ∀ (g : ℂ → ℂ) (K : ℝ) (D : ℕ), Differentiable ℂ g → Poly g → 3 ≤ K → (3 : ℝ) ^ D ≤ K →
  (∀ s : ℂ, |s.re - 1 / 2| = R → ‖g s‖ ≤ K * (1 + |s.im|) ^ D) → ∀ s ∈ Metric.closedBall (2 : ℂ) 5, ‖g s‖ ≤ K ^ A
def Core : Prop := ∀ R : ℕ, 7 ≤ R → ∃ c > (0 : ℝ), ∀ (g h : ℂ → ℂ) (K β : ℝ) (D : ℕ), Differentiable ℂ g → Differentiable ℂ h → Poly g →
  3 ≤ K → (3 : ℝ) ^ D ≤ K → (∀ s : ℂ, |s.re - 1 / 2| = R → ‖g s‖ ≤ K * (1 + |s.im|) ^ D) → 1 ≤ ‖g 2‖ →
  (∀ s : ℂ, 1 < s.re → g s ≠ 0) → AntitoneOn (fun σ : ℝ => ‖g σ‖ / (σ - 1) ^ 3) (Ioi 1) →
  (∀ s, g s = (s - β) ^ 4 * h s) → β ≤ 1 - c / Real.log K
def dF (t : Multiset ℂ) (X : ℂ) : ℂ := (t.map fun a => 1 - a * X).prod
def tn (s t : Multiset ℂ) : Multiset ℂ := s.bind fun a => t.map (a * ·)
end CyclicBaseChange.L
end
end
section
open Filter Topology Set Complex Metric
noncomputable section
namespace CyclicBaseChange.L.JensenEstimates

def P (L : List ℂ) (s : ℂ) : ℂ := (L.map fun ρ => s - ρ).prod

structure Good (g : ℂ → ℂ) (L : List ℂ) (u : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ u
  mem : ∀ ρ ∈ L, ‖ρ - 2‖ ≤ 2
  eq : ∀ s, g s = P L s * u s

end CyclicBaseChange.L.JensenEstimates
end
end
section
open Filter Topology Set Complex
noncomputable section
namespace CyclicBaseChange.L.PhragmenLindelofStrip

lemma w_re (R : ℝ) (s : ℂ) : (s + ((R + 1 : ℝ) : ℂ)).re = s.re + R + 1 := by
  simp only [add_re, ofReal_re]; ring

lemma w_im (R : ℝ) (s : ℂ) : (s + ((R + 1 : ℝ) : ℂ)).im = s.im := by
  simp

lemma one_le_w {R : ℝ} {s : ℂ} (h : 1 / 2 - R ≤ s.re) : 1 ≤ ‖s + ((R + 1 : ℝ) : ℂ)‖ := by
  have h1 := Complex.abs_re_le_norm (s + ((R + 1 : ℝ) : ℂ))
  rw [w_re] at h1
  have h2 := le_abs_self (s.re + R + 1)
  linarith

lemma lb_w {R : ℝ} {s : ℂ} (h : 1 / 2 - R ≤ s.re) : 1 + |s.im| ≤ 2 * ‖s + ((R + 1 : ℝ) : ℂ)‖ := by
  have h1 := one_le_w h
  have h2 := Complex.abs_im_le_norm (s + ((R + 1 : ℝ) : ℂ))
  rw [w_im] at h2
  linarith

lemma w_ne {R : ℝ} {s : ℂ} (h : 1 / 2 - R ≤ s.re) : s + ((R + 1 : ℝ) : ℂ) ≠ 0 := by
  intro h0
  have := one_le_w h
  rw [h0] at this
  simp at this
  linarith

lemma quot_le {R : ℝ} {s : ℂ} (g : ℂ → ℂ) (D : ℕ) (h : 1 / 2 - R ≤ s.re) :
    ‖g s / (s + ((R + 1 : ℝ) : ℂ)) ^ D‖ ≤ ‖g s‖ := by
  rw [norm_div, norm_pow]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ (one_le_w h))

lemma quot_bd {R K : ℝ} {s : ℂ} (g : ℂ → ℂ) (D : ℕ) (h : 1 / 2 - R ≤ s.re) (hK : 0 ≤ K)
    (hD : (2 : ℝ) ^ D ≤ K) (hb : ‖g s‖ ≤ K * (1 + |s.im|) ^ D) :
    ‖g s / (s + ((R + 1 : ℝ) : ℂ)) ^ D‖ ≤ K ^ 2 := by
  have hw := one_le_w h
  have hp : 0 < ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D := by positivity
  rw [norm_div, norm_pow, div_le_iff₀ hp]
  have h1 : (1 + |s.im|) ^ D ≤ (2 * ‖s + ((R + 1 : ℝ) : ℂ)‖) ^ D :=
    pow_le_pow_left₀ (by positivity) (lb_w h) D
  rw [mul_pow] at h1
  calc ‖g s‖ ≤ K * (1 + |s.im|) ^ D := hb
    _ ≤ K * (2 ^ D * ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D) := by gcongr
    _ = K * 2 ^ D * ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D := by ring
    _ ≤ K * K * ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D := by gcongr
    _ = K ^ 2 * ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D := by ring

lemma one_add_pow_le_double_exp (N : ℕ) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (1 + t) ^ N ≤ (N.factorial * Real.exp 1) * Real.exp (1 / c * Real.exp (c * t)) := by
  have h1 := Real.pow_div_factorial_le_exp (x := 1 + t) (by linarith) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  rw [div_le_iff₀ hf] at h1
  have h2 : t ≤ 1 / c * Real.exp (c * t) := by
    have := Real.add_one_le_exp (c * t)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
    nlinarith
  have h3 : Real.exp t ≤ Real.exp (1 / c * Real.exp (c * t)) := Real.exp_le_exp.2 h2
  calc (1 + t) ^ N ≤ Real.exp (1 + t) * N.factorial := h1
    _ = (N.factorial * Real.exp 1) * Real.exp t := by rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr

theorem strip {R K : ℝ} (hR : 0 < R) (g : ℂ → ℂ) (D : ℕ) (hg : Differentiable ℂ g) (hP : Poly g)
    (hK : 0 ≤ K) (hD : (2 : ℝ) ^ D ≤ K)
    (hb : ∀ s : ℂ, |s.re - 1 / 2| = R → ‖g s‖ ≤ K * (1 + |s.im|) ^ D) {s : ℂ}
    (h1 : 1 / 2 - R ≤ s.re) (h2 : s.re ≤ 1 / 2 + R) :
    ‖g s‖ ≤ K ^ 2 * ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D := by
  have hp : 0 < ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D := pow_pos (lt_of_lt_of_le one_pos (one_le_w h1)) D
  rw [← div_le_iff₀ hp, ← norm_pow, ← norm_div]
  obtain ⟨f, hfdef⟩ : ∃ f : ℂ → ℂ, ∀ z, f z = g z / (z + ((R + 1 : ℝ) : ℂ)) ^ D := ⟨_, fun _ => rfl⟩
  have hfe : f = fun z => g z / (z + ((R + 1 : ℝ) : ℂ)) ^ D := funext hfdef
  rw [← hfdef]
  have hdiff : ∀ z : ℂ, 1 / 2 - R ≤ z.re → DifferentiableAt ℂ f z := fun z hz => by
    rw [hfe]
    exact (hg z).fun_div ((differentiableAt_id.add_const _).fun_pow D) (pow_ne_zero _ (w_ne hz))
  have hcl : closure (re ⁻¹' Ioo (1 / 2 - R) (1 / 2 + R)) ⊆ {z : ℂ | 1 / 2 - R ≤ z.re} :=
    closure_minimal (fun z hz => le_of_lt hz.1) (isClosed_le continuous_const continuous_re)
  have hfd : DiffContOnCl ℂ f (re ⁻¹' Ioo (1 / 2 - R) (1 / 2 + R)) :=
    DifferentiableOn.diffContOnCl fun z hz => (hdiff z (hcl hz)).differentiableWithinAt
  have hc : 0 < Real.pi / (4 * R) := by positivity
  have hlt : Real.pi / (4 * R) < Real.pi / (1 / 2 + R - (1 / 2 - R)) := by
    have : 1 / 2 + R - (1 / 2 - R) = 2 * R := by ring
    rw [this]
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hB : ∃ c < Real.pi / (1 / 2 + R - (1 / 2 - R)), ∃ B,
      f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (1 / 2 - R) (1 / 2 + R))]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨_, hlt, 1 / (Real.pi / (4 * R)), ?_⟩
    obtain ⟨C, N, hC⟩ := hP (1 / 2 - R) (1 / 2 + R)
    refine Asymptotics.IsBigO.of_bound (|C| * (N.factorial * Real.exp 1)) ?_
    refine eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_)
    have hz1 : 1 / 2 - R ≤ z.re := le_of_lt hz.1
    have hz2 : z.re ≤ 1 / 2 + R := le_of_lt hz.2
    have e1 := one_add_pow_le_double_exp N hc (abs_nonneg z.im)
    rw [Real.norm_eq_abs, Real.abs_exp]
    calc ‖f z‖ ≤ ‖g z‖ := by rw [hfdef]; exact quot_le g D hz1
      _ ≤ C * (1 + |z.im|) ^ N := hC z hz1 hz2
      _ ≤ |C| * (1 + |z.im|) ^ N := by gcongr; exact le_abs_self C
      _ ≤ |C| * ((N.factorial * Real.exp 1) * _) := by gcongr
      _ = _ := by ring
  have ha : ∀ z : ℂ, z.re = 1 / 2 - R → ‖f z‖ ≤ K ^ 2 := fun z hz => by
    have e : 1 / 2 - R - 1 / 2 = -R := by ring
    rw [hfdef]
    exact quot_bd g D hz.ge hK hD (hb z (by rw [hz, e, abs_neg, abs_of_pos hR]))
  have hbb : ∀ z : ℂ, z.re = 1 / 2 + R → ‖f z‖ ≤ K ^ 2 := fun z hz => by
    have e : 1 / 2 + R - 1 / 2 = R := by ring
    rw [hfdef]
    exact quot_bd g D (by rw [hz]; linarith) hK hD (hb z (by rw [hz, e, abs_of_pos hR]))
  exact PhragmenLindelof.vertical_strip hfd hB ha hbb h1 h2

theorem ld (g : ℂ → ℂ) (hg : Differentiable ℂ g) (hn : ∀ s : ℂ, 1 < s.re → g s ≠ 0)
    (hA : AntitoneOn (fun σ : ℝ => ‖g σ‖ / (σ - 1) ^ 3) (Ioi 1)) (σ : ℝ) (hσ : 1 < σ) :
    (deriv g σ / g σ).re ≤ 3 / (σ - 1) := by
  have hF : AntitoneOn (fun x : ℝ => ‖g x‖ ^ 2 / (x - 1) ^ 6) (Ioi 1) := by
    intro x hx y hy hxy
    have hx' : (0 : ℝ) < x - 1 := sub_pos.2 hx
    have hy' : (0 : ℝ) < y - 1 := sub_pos.2 hy
    have h := hA hx hy hxy
    have h0 : 0 ≤ ‖g y‖ / (y - 1) ^ 3 := by positivity
    have h2 := pow_le_pow_left₀ h0 h 2
    simp only [div_pow, ← pow_mul] at h2
    simpa using h2
  have hs : (0 : ℝ) < σ - 1 := sub_pos.2 hσ
  have hG : HasDerivAt (fun y : ℝ => g y) (deriv g σ) σ := (hg σ).hasDerivAt.comp_ofReal
  have hN := hG.norm_sq
  have hP : HasDerivAt (fun x : ℝ => (x - 1) ^ 6) (6 * (σ - 1) ^ 5) σ := by
    simpa using ((hasDerivAt_id' σ).sub_const 1).fun_pow 6
  have hQ := hN.fun_div hP (by positivity)
  have hW := hF.derivWithin_nonpos (x := σ)
  rw [hQ.hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffWithinAt hσ)] at hW
  have hgn : g σ ≠ 0 := hn σ (by simpa using hσ)
  have hnp : 0 < ‖g σ‖ ^ 2 := by positivity
  set I := inner ℝ (g σ) (deriv g σ) with hI
  have hI1 : I * (σ - 1) ≤ 3 * ‖g σ‖ ^ 2 := by
    have hd : (0 : ℝ) < ((σ - 1) ^ 6) ^ 2 := by positivity
    rw [div_le_iff₀ hd, zero_mul, sub_nonpos] at hW
    have h5 : (0 : ℝ) < (σ - 1) ^ 5 := by positivity
    have : (I * (σ - 1)) * (2 * (σ - 1) ^ 5) ≤ (3 * ‖g σ‖ ^ 2) * (2 * (σ - 1) ^ 5) := by
      nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hI2 : (deriv g σ / g σ).re = I / ‖g σ‖ ^ 2 := by
    rw [hI, Complex.inner, Complex.div_re, ← Complex.normSq_eq_norm_sq]
    simp only [mul_re, conj_re, conj_im]
    ring
  rw [hI2, div_le_div_iff₀ hnp hs]
  linarith

end CyclicBaseChange.L.PhragmenLindelofStrip
end
end
section
open Filter Topology Set Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.L
namespace EulerProductPowerSums

theorem eulerPoly_cons₂ (a : ℂ) (m : Multiset ℂ) (X : ℂ) : dF (a ::ₘ m) X = (1 - a * X) * dF m X := by
  simp [dF]

def ps (m : Multiset ℂ) (k : ℕ) : ℂ := (m.map (· ^ k)).sum

def W (t : Multiset ℂ) : Multiset ℂ := tn t (t.map (·⁻¹))

theorem one_sub_ne {w : ℂ} (h : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro e
  have : w = 1 := by linear_combination -e
  rw [this] at h
  simp at h

theorem hs_one (a : ℂ) (x : ℝ) (ha : ‖a‖ = 1) (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun k : ℕ => (a ^ k).re * (x ^ k / k)) (-Real.log ‖1 - a * x‖) := by
  have hz : ‖a * (x : ℂ)‖ < 1 := by simpa [ha, abs_of_nonneg h0] using h1
  have h := Complex.reCLM.hasSum (hasSum_taylorSeries_neg_log hz)
  convert h using 1
  · funext k
    have : (a * (x : ℂ)) ^ k / (k : ℂ) = ((x ^ k / k : ℝ) : ℂ) * a ^ k := by
      push_cast
      rw [mul_pow]
      ring
    rw [this]
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]
    ring
  · simp [Complex.log_re]

theorem hs (m : Multiset ℂ) (hm : ∀ a ∈ m, ‖a‖ = 1) (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    dF m x ≠ 0 ∧ HasSum (fun k : ℕ => (ps m k).re * (x ^ k / k)) (-Real.log ‖dF m x‖) := by
  induction m using Multiset.induction_on with
  | empty => simp [dF, ps, hasSum_zero]
  | cons a m ih =>
    have ha : ‖a‖ = 1 := hm a (Multiset.mem_cons_self a m)
    obtain ⟨i1, i2⟩ := ih fun b hb => hm b (Multiset.mem_cons_of_mem hb)
    have hz : ‖a * (x : ℂ)‖ < 1 := by simpa [ha, abs_of_nonneg h0] using h1
    have n1 := one_sub_ne hz
    refine ⟨by rw [eulerPoly_cons₂]; exact mul_ne_zero n1 i1, ?_⟩
    have h := (hs_one a x ha h0 h1).add i2
    convert h using 1
    · funext k
      simp only [ps, Multiset.map_cons, Multiset.sum_cons, Complex.add_re]
      ring
    · rw [eulerPoly_cons₂, norm_mul, Real.log_mul (norm_ne_zero_iff.2 n1) (norm_ne_zero_iff.2 i1)]
      ring

end EulerProductPowerSums
end CyclicBaseChange.L
end
end

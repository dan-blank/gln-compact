import Functoriality.SmallRank.PadicGroups.LocalSections.SphericalSection
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.CompactIntegration
import Functoriality.SmallRank.LFunctions.LocalFactors.LaurentEntire
import Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer.LF
open AdelicSymplecticBasics

def Ent (r : ℂ → ℂ) : Prop := Differentiable ℂ r ∧ LocalFactorsTheory.BddStrips r
theorem Ent.mul {r r' : ℂ → ℂ} (h : Ent r) (h' : Ent r') : Ent fun s => r s * r' s := by
  refine ⟨h.1.mul h'.1, fun a b => ?_⟩
  obtain ⟨C, hC⟩ := h.2 a b
  obtain ⟨C', hC'⟩ := h'.2 a b
  refine ⟨C * C', fun s h1 h2 => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC s h1 h2) (hC' s h1 h2) (norm_nonneg _) ((norm_nonneg _).trans (hC s h1 h2))
theorem l1_ent {q : ℝ} (hq : 1 < q) {r : ℂ → ℂ} (h : LocalFactorsTheory.IsLaurentPolynomialInPower q r) : Ent r :=
  ⟨(LocalFactorsTheory.laurentEntire q r hq h).1, (LocalFactorsTheory.laurentEntire q r hq h).2.2⟩
theorem line {σ : Type} [Fintype σ] {q : ℝ} (hq : 1 < q) {G : (σ → ℂ) → ℂ} (h : LocalFactorsTheory.Laurent q G)
    (z : σ → ℂ) : LocalFactorsTheory.IsLaurentPolynomialInPower q fun s => G fun i => z i + s := by
  obtain ⟨P, N, hP⟩ := h
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
  have hc : (∏ i, (q : ℂ) ^ z i) ^ N ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => by simp [Complex.cpow_eq_zero_iff, q0])
  refine ⟨Polynomial.C ((∏ i, (q : ℂ) ^ z i) ^ N)⁻¹ *
    MvPolynomial.aeval (fun i => Polynomial.C ((q : ℂ) ^ z i) * Polynomial.X) P,
    Fintype.card σ * N, fun s => ?_⟩
  have e : LocalFactorsTheory.powerPoint q (fun i => z i + s) = fun i => (q : ℂ) ^ z i * (q : ℂ) ^ s := by
    funext i; simp [LocalFactorsTheory.powerPoint, Complex.cpow_add _ _ q0]
  have h1 := hP fun i => z i + s
  rw [e] at h1
  have h2 : Polynomial.eval ((q : ℂ) ^ s) (MvPolynomial.aeval
      (fun i => Polynomial.C ((q : ℂ) ^ z i) * Polynomial.X) P) =
      MvPolynomial.eval (fun i => (q : ℂ) ^ z i * (q : ℂ) ^ s) P := by
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    simp [MvPolynomial.coe_aeval_eq_eval]
  rw [Polynomial.eval_mul, Polynomial.eval_C, h2, ← h1, Finset.prod_mul_distrib, mul_pow]
  simp only [Finset.prod_const, Finset.card_univ, pow_mul]
  field_simp
theorem line_ent {σ : Type} [Fintype σ] {q : ℝ} (hq : 1 < q) {G : (σ → ℂ) → ℂ} (h : LocalFactorsTheory.Laurent q G)
    (z : σ → ℂ) : Ent fun s => G fun i => z i + s := l1_ent hq (line hq h z)
theorem eq_of_half {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (c X : ℝ)
    (hc : c ≠ 0) (h : ∀ s : ℂ, X < c * s.re → f s = g s) : f = g := by
  have o : IsOpen {s : ℂ | X < c * s.re} := isOpen_lt continuous_const (by fun_prop)
  have m : (((X + 1) / c : ℝ) : ℂ) ∈ {s : ℂ | X < c * s.re} := by
    simp only [Set.mem_setOf_eq, Complex.ofReal_re]; rw [mul_div_cancel₀ _ hc]; linarith
  exact AnalyticOnNhd.eq_of_eventuallyEq (hf.differentiableOn.analyticOnNhd isOpen_univ)
    (hg.differentiableOn.analyticOnNhd isOpen_univ) (Filter.eventually_of_mem (o.mem_nhds m) h)
theorem mul_ne {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (h1 : ∃ s, f s ≠ 0)
    (h2 : ∃ s, g s ≠ 0) : (fun s => f s * g s) ≠ 0 := fun h => by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (hf.differentiableOn.analyticOnNhd isOpen_univ)
    (hg.differentiableOn.analyticOnNhd isOpen_univ) (fun x _ => congrFun h x) isPreconnected_univ with a | a
  · exact hs (a s trivial)
  · exact ht (a t trivial)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
variable {M : Mp n v ψ}
end SymplecticTransfer.LF

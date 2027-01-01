import GaussianModel.RankTwo.Automorphic.Ideals.Moments
import GaussianModel.RankTwo.Automorphic.Ideals.DegreeOnePrimes
import GaussianModel.Foundations.Hecke.Landau
import GaussianModel.Foundations.Hecke.LFunctions.PrimePowers

noncomputable section
namespace Automorphic.Opposite
open Filter Topology MeasureTheory ComplexConjugate
open GaussianFoundations.HeckeCharacters₂ (laplace Converges isOpen_re)
open Complex (exp)

theorem converges_of_exp {Ω : Type} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {μ : Measure Ω} {X R : Ω → ℝ} {A : ℂ → ℂ}
    (x : ∀ i, 1 / 2 ≤ X i) (p : ∀ i, 0 ≤ R i) (d : DifferentiableOn ℂ A {s | 0 < s.re}) (c : Converges μ X (R ·) 1)
    (e : ∀ s, 1 < s.re → A s = exp (laplace μ X (R ·) s)) : Converges μ X (R ·) 0 := fun s l => by
  by_contra n
  have z i : 0 ≤ X i := one_half_pos.le.trans (x i)
  obtain ⟨β, b⟩ := Real.exists_isGLB (s := {γ | Converges μ X (R ·) γ}) ⟨1, c⟩ ⟨s.re, fun γ k => not_lt.1 fun l => n (k s l)⟩
  replace l := l.trans_le (b.2 fun γ k => not_lt.1 fun l => n (k s l))
  have C : Converges μ X (R ·) β := fun s l => have ⟨_, k, _, l⟩ := b.exists_between l; k s l
  have a := d.analyticOnNhd (isOpen_re 0)
  have E : Set.EqOn A (fun s => exp (laplace μ X (R ·) s)) {s | β < s.re} :=
    (a.mono fun _ => l.trans).eqOn_of_preconnected_of_eventuallyEq (fun s l => (C.analyticAt .of_discrete s l).cexp)
      (convex_halfSpace_re_gt β).isPreconnected (z₀ := 2) ((b.1 c).trans_lt (by simp)) (eventually_of_mem ((isOpen_re 1).mem_nhds (by simp)) e)
  have o : 1 ≤ (A β).re := ge_of_tendsto (x := 𝓝[>] β) (f := fun y : ℝ => (A y).re)
    (ContinuousAt.continuousWithinAt (by have := (a β l).continuousAt; fun_prop)) (eventually_nhdsWithin_of_forall fun y l => by
      simp only [E (x := y) l, GaussianFoundations.HeckeCharacters₂.laplace_ofReal, Complex.exp_ofReal_re]
      exact Real.one_le_exp (integral_nonneg fun i => mul_nonneg (Real.exp_nonneg _) (p i)))
  obtain ⟨γ, u, k⟩ := GaussianFoundations.HeckeCharacters₂.landau (μ := μ) (X := X) (β := β) (R := fun i => X i * R i) .of_discrete (.of_forall z) (fun i => mul_nonneg (z i) (p i))
    (fun s l => by simpa using C.deriv .of_discrete s l) ((a β l).deriv.div (a β l) (Complex.ne_zero_of_re_pos (one_pos.trans_le o))).neg
    (.of_forall fun s l => by
      rw [Pi.neg_apply, Pi.div_apply, E.deriv (isOpen_re β) l, (C.hasDerivAt .of_discrete l).cexp.deriv, E l]
      simp [laplace, integral_neg, neg_div])
  refine u.not_ge (b.1 fun s l => ((k s l).bdd_mul (c := 2) (f := fun i => (X i : ℂ)⁻¹) Measurable.of_discrete.aestronglyMeasurable
    (.of_forall fun i => ?_)).congr (.of_forall fun i => ?_))
  · grw [norm_inv, Complex.norm_of_nonneg (z i), ← x]; simp
  have : (X i : ℂ) ≠ 0 := mod_cast (one_half_pos.trans_le (x i)).ne'
  push_cast; field_simp

theorem hasSum_log {ι : Type} {u : ι → ℂ} (l : ∀ i, ‖u i‖ < 1) (s : Summable (‖u ·‖)) :
    ∃ z, HasSum (fun x : ι × ℕ+ => u x.1 ^ (x.2 : ℕ) / (x.2 : ℕ)) z ∧ HasProd (fun i => (1 - u i)⁻¹) (exp z) := by
  obtain ⟨z, h⟩ : Summable fun x : ι × ℕ => u x.1 ^ (x.2 + 1) / (x.2 + 1 : ℕ) :=
    (summable_prod_geometric (fun _ => norm_nonneg _) l s 0).of_norm_bounded fun x => by
      rw [norm_div, Complex.norm_natCast, norm_pow, pow_zero, one_mul]; exact div_le_self (by positivity) (by simp)
  refine ⟨z, ((Equiv.refl ι).prodCongr Equiv.pnatEquivNat.symm).hasSum_iff.1 h, (h.prod_fiberwise (g := fun i => -Complex.log (1 - u i)) fun i => ?_).cexp.congr_fun fun i => ?_⟩
  · simpa using (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log (l i))
  rw [Function.comp, Complex.exp_neg, Complex.exp_log (isUnit_one_sub_of_norm_lt_one (l i)).ne_zero]

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {c d : Place F → ℕ → ℂ} {s a b : ℂ}

theorem not_summable_weight : ¬Summable fun v : Place F => Real.log (pnorm v) / pnorm v := fun h => by
  obtain ⟨S, k⟩ := h.vanishing (Iio_mem_nhds one_half_pos)
  obtain ⟨P, a, b⟩ := (((tendsto_primeSum_one F zero_le_one).eventually_const_lt one_half_lt_one).and
    (eventually_primeWindow (degOne_le S.eventually_cofinite_notMem))).exists
  exact a.not_gt (by simpa [primeSum_eq] using k _ (Finset.disjoint_left.2 (b 1)))

end Automorphic.Opposite

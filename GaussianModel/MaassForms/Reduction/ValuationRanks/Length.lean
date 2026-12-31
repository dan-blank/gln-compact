import GaussianModel.MaassForms.Reduction.ValuationRanks.TensorElementaryDivisors
import Mathlib.Probability.Moments.Variance

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations Lin.Sub Filter Topology MeasureTheory
open ProbabilityTheory (variance)
open GaussianFoundations.Places (val)
open Set (Iic Ioi Icc univ)
noncomputable section

theorem chebyshev {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : MemLp (fun e => e) 2 μ) {c : ℝ} (p : 0 < c) :
    μ.real (Iic (∫ e, e ∂μ - c)) ≤ variance (fun e => e) μ / c ^ 2 ∧ 1 - μ.real (Iic (∫ e, e ∂μ + c)) ≤ variance (fun e => e) μ / c ^ 2 := by
  have := ENNReal.toReal_le_of_le_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg ..) (sq_nonneg _)) (ProbabilityTheory.meas_ge_le_variance_div_sq h p)
  rw [← probReal_compl_eq_one_sub measurableSet_Iic]
  constructor <;> refine (measureReal_mono fun x => ?_).trans this <;> simp <;> grind

abbrev Aut (L : Lin) := (L.Map Unit Unit)ˣ

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {s t s' t' : ℝ} {a : L.Map ι κ} {τ τ' : Aut L}

def copy (g : Equiv.Perm Site) : Aut L →* Aut L := Units.map ((perm g).onEnd Unit).toMonoidHom
@[simp] theorem val_copy (g) (τ : Aut L) : (copy g τ).1 = (perm g).onMap τ.1 := rfl

omit [World L] in
theorem graph_inv (τ : Aut L) : τ⁻¹.1.graph = τ.1.graph.relSymm := rel_ext fun x y => by
  simp only [Lin.Map.rel_graph, rel_relSymm]; constructor <;> rintro rfl <;> simp [← Lin.Map.mul_apply]

def autOver (P : Class L) : Subgroup (Aut L) where
  carrier := {τ | P.HasMap τ.1}
  one_mem' := .one
  mul_mem' := .comp
  inv_mem' {τ} h := show P _ from graph_inv τ ▸ P.relSymm h

variable [Sheaves L] [Places L] {v : L.Place} (ϖ : Powers v)

namespace Powers

def LiesIn (τ : Aut L) (s t : ℝ) : Prop := ϖ.r s τ.1 ≤ 0 ∧ ϖ.r (-t) τ⁻¹.1 ≤ 0

def len (a : L.Map ι κ) : ℝ := ∫ e, e ∂ϖ.law a

theorem r_add_inverse {c : L.Map κ ι} (h : c.comp a = 1) (k : a.comp c = 1) (s) : ϖ.r s a + ϖ.r (-s) c ≤ Nat.card ι := by
  replace h : (ϖ s • c).comp ((ϖ s)⁻¹ • a) = 1 := by simpa
  replace k : ((ϖ s)⁻¹ • a).comp (ϖ s • c) = 1 := by simpa
  have := pol_add_inv (x := val v) (a := (ϖ s)⁻¹ • a) (c := ϖ s • c) (by rw [h, pol_one]) (by rw [k, pol_one])
    (fun _ => DFunLike.congr_fun k _) fun _ => DFunLike.congr_fun h _
  rw [h] at this; simpa [← ϖ.r_at_zero] using this

theorem r_add_inv_le (τ : Aut L) (s) : ϖ.r s τ.1 + ϖ.r (-s) τ⁻¹.1 ≤ 1 := by simpa using ϖ.r_add_inverse τ.inv_mul τ.mul_inv s

theorem le_r_add_inv (τ : Aut L) (l : 0 < s + t) : 1 ≤ ϖ.r s τ.1 + ϖ.r t τ⁻¹.1 := by
  simpa [← Lin.Map.mul_eq_comp, ϖ.r_one l] using ϖ.r_comp s t τ⁻¹.1 τ.1

variable {ϖ}

theorem LiesIn.one : ϖ.LiesIn 1 0 0 := by simp [LiesIn, r_at_zero]
theorem LiesIn.inv (h : ϖ.LiesIn τ s t) : ϖ.LiesIn τ⁻¹ (-t) (-s) := by simpa [LiesIn] using h.symm
theorem LiesIn.copy (h : ϖ.LiesIn τ s t) (g) : ϖ.LiesIn (copy g τ) s t := by simpa only [LiesIn, ← map_inv, val_copy, r_perm] using h

theorem LiesIn.mono (h : ϖ.LiesIn τ s t) (a : s' ≤ s) (b : t ≤ t') : ϖ.LiesIn τ s' t' :=
  ⟨(ϖ.r_mono _ a).trans h.1, (ϖ.r_mono _ (neg_le_neg b)).trans h.2⟩

theorem LiesIn.mul (h : ϖ.LiesIn τ s t) (h' : ϖ.LiesIn τ' s' t') : ϖ.LiesIn (τ * τ') (s + s') (t + t') :=
  ⟨(ϖ.r_comp ..).trans (add_nonpos h.1 h'.1), neg_add_rev t t' ▸ (ϖ.r_comp ..).trans (add_nonpos h'.2 h.2)⟩

theorem LiesIn.pow (h : ϖ.LiesIn τ s t) (n : ℕ) : ϖ.LiesIn (τ ^ n) (n * s) (n * t) := by
  induction n with
  | zero => simpa using .one
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul h

theorem LiesIn.one_le (h : ϖ.LiesIn τ s t) (l : t < t') : 1 ≤ ϖ.r t' τ.1 := by linarith [h.2, ϖ.le_r_add_inv τ (s := t') (t := -t) (by linarith)]

variable (ϖ) in
def bounded : Subgroup (Aut L) where
  carrier := {τ | ∃ s t, ϖ.LiesIn τ s t}
  one_mem' := ⟨_, _, .one⟩
  mul_mem' := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, h.mul h'⟩
  inv_mem' := fun ⟨_, _, h⟩ => ⟨_, _, h.inv⟩

theorem Bounded.of_mem (h : τ ∈ ϖ.bounded) : ϖ.Bounded τ.1 := let ⟨s, t, h⟩ := h; ⟨s, _, h.1, (rk_le_one _).trans (h.one_le (lt_add_one t))⟩

theorem Bounded.law_univ (h : ϖ.Bounded a) : (ϖ.law a).real univ = rk a.range :=
  let ⟨_, t, l, h⟩ := h; (ϖ.law_univ_le l).antisymm (h.trans ((ϖ.hasLaw l (lt_add_one t)).1.trans (measureReal_mono (by simp))))

theorem ae_lt (h : ϖ.r s a ≤ 0) (l : t < s) : ∀ᵐ e ∂ϖ.law a, t < e := by
  simpa [ae_iff, Set.Iic] using (measureReal_eq_zero_iff (μ := ϖ.law a) (s := Iic t)).1 (((ϖ.hasLaw h l).2.trans h).antisymm measureReal_nonneg)

theorem Bounded.memLp (h : ϖ.Bounded a) : MemLp (fun e => e) 2 (ϖ.law a) := by
  have ⟨s, t, lo, hi⟩ := h
  have : ∀ᵐ e ∂ϖ.law a, e ∈ Iic (t + 1) := (measureReal_eq_zero_iff (μ := ϖ.law a) (s := (Iic (t + 1))ᶜ)).1 <| le_antisymm ((measureReal_compl measurableSet_Iic).trans_le (by
    linarith [h.law_univ, ϖ.hasLaw lo (lt_add_one t)])) measureReal_nonneg
  exact memLp_of_bounded (((ae_lt lo (sub_one_lt s)).and this).mono fun _ h => ⟨h.1.le, h.2⟩) aestronglyMeasurable_id 2

theorem Bounded.integrable (h : ϖ.Bounded a) : Integrable (fun e => e) (ϖ.law a) := h.memLp.integrable (by simp)

variable [HasCopies L]

end Powers
end
end Maass.Reduction.ValuationRanks.Valuations

import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.PolesStatement
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.TranslationAnnihilators
import Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Gamma
section
open Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData
variable {W : AutomorphicData} {F K : TotallyRealSubfield}

theorem summable_residueCard_rpow_neg₃ (S : Finset (Pl K)) {σ : ℝ} (h : 1 < σ) :
    Summable fun v : Out S => (qv v.1 : ℝ) ^ (-σ) := by
  have h0 := (DirichletSeriesPositivity.placesNF K.K ∅ Set.finite_empty).2.1 σ h
  have h1 : Summable fun v : TotallyRealFieldFinitePlace K => (qv v : ℝ) ^ (-σ) := by
    rw [← (Equiv.Set.univ (TotallyRealFieldFinitePlace K)).summable_iff]
    rw [Set.compl_empty] at h0
    exact h0
  exact h1.subtype {v | Sum.inl v ∉ S}

theorem eul_diff {c : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S : Finset (Pl K)} {n b : ℝ}
    (hc : ∀ v, Sum.inl v ∉ S → ∀ k : ℕ, ‖c v k‖ ≤ n * (qv v : ℝ) ^ (k * b)) {s : ℂ}
    (hs : 1 + b < s.re) : Summable (term c S s) ∧ AnalyticAt ℂ (fun s => ∑' x, term c S s x) s := by
  obtain ⟨σ, h1, h2⟩ := exists_between hs
  let u : Out S × ℕ → ℝ := fun x => (|n| * (qv x.1.1 : ℝ) ^ (-(σ - b))) * ((2 : ℝ) ^ (-(σ - b))) ^ x.2
  have hu : Summable u :=
    Summable.mul_of_nonneg (f := fun v : Out S => |n| * (qv v.1 : ℝ) ^ (-(σ - b)))
      (g := fun k : ℕ => ((2 : ℝ) ^ (-(σ - b))) ^ k) ((summable_residueCard_rpow_neg₃ S (by linarith)).mul_left _)
      (summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
      (fun _ => by positivity) fun _ => by positivity
  have hb : ∀ x, ∀ w ∈ {w : ℂ | σ < w.re}, ‖term c S w x‖ ≤ u x := by
    intro x w hw
    have hw : σ < w.re := hw
    have q2 : (2 : ℝ) ≤ qv x.1.1 := by exact_mod_cast two_le_qv₂ x.1.1
    have q0 : (0 : ℝ) < qv x.1.1 := by linarith
    have k0 : (0 : ℝ) ≤ x.2 := Nat.cast_nonneg _
    have e1 : ‖(qv x.1.1 : ℂ) ^ (-((x.2 + 1 : ℂ) * w))‖ = (qv x.1.1 : ℝ) ^ (-((x.2 + 1) * w.re)) := by
      rw [show (qv x.1.1 : ℂ) = ((qv x.1.1 : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos q0]; simp
    have e2 : (1 : ℝ) ≤ ‖(x.2 + 1 : ℂ)‖ := by
      rw [show (x.2 + 1 : ℂ) = ((x.2 + 1 : ℕ) : ℂ) by simp, Complex.norm_natCast]; simp
    rw [term, norm_div, norm_mul, e1]
    refine (div_le_self (by positivity) e2).trans ?_
    have := (hc _ x.1.2 (x.2 + 1)).trans (mul_le_mul_of_nonneg_right (le_abs_self n) (by positivity))
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
    simp only [u, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg n)
    rw [← Real.rpow_add q0]
    calc _ ≤ (qv x.1.1 : ℝ) ^ (-(σ - b) + -(σ - b) * x.2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; nlinarith)
      _ = (qv x.1.1 : ℝ) ^ (-(σ - b)) * ((qv x.1.1 : ℝ) ^ (-(σ - b))) ^ x.2 := by
          rw [Real.rpow_add q0, Real.rpow_mul_natCast q0.le]
      _ ≤ _ := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (Real.rpow_le_rpow_of_nonpos (by norm_num) q2 (by linarith)) _) (by positivity)
  have hU : IsOpen {w : ℂ | σ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨.of_norm_bounded hu fun x => hb x s h2, ?_⟩
  refine (Complex.differentiableOn_tsum_of_summable_norm hu (fun x => ?_) hU hb).analyticAt
    (hU.mem_nhds h2)
  refine Differentiable.differentiableOn ?_
  unfold term
  refine Differentiable.div_const (Differentiable.const_mul ?_ _) _
  exact Differentiable.const_cpow (by fun_prop) (.inl (residueCard_cast_ne_zero₇ _))

theorem tr_bound (H : LocalFacts W) {φ : W.Fam K} {v : TotallyRealFieldFinitePlace K} {b : ℝ} (u : Unr (φ (.inl v)))
    (hb : ∀ a ∈ φ (.inl v), |a.2| ≤ b) (k : ℕ) :
    ‖tr φ v k‖ ≤ parameterDim (φ (.inl v)) * (qv v : ℝ) ^ (k * b) := by
  have q2 : (2 : ℝ) ≤ qv v := by exact_mod_cast two_le_qv₂ v
  have hq : 0 < (W.loc K (.inl v)).q := by rw [H.q_eq]; linarith
  rw [← (H.laws _ _).card_unr u, tr, DirichletSeriesPositivity.trPow]
  refine (norm_multiset_sum_le _).trans ?_
  refine (Multiset.sum_le_card_nsmul _ ((qv v : ℝ) ^ (k * b)) fun x hx => ?_).trans (by simp [sat])
  simp only [Multiset.map_map, Multiset.mem_map, Function.comp] at hx
  obtain ⟨α, hα, rfl⟩ := hx
  obtain ⟨a, ha, e⟩ := (H.laws _ _).norm_sat hq u hα
  rw [norm_pow, e, H.q_eq, ← Real.rpow_mul_natCast (by linarith)]
  have := (abs_le.1 (hb a ha)).1
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])

end SymmetricPowerDeduction
end
section
open Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData
variable {W : AutomorphicData} {F K : TotallyRealSubfield}

theorem toRealWeilRep_inl (c : Bool × ℝ) (x : ℝ) (m) : toRealWeilRep ((.inl c, x) ::ₘ m)
    = ((c.1, (x : ℂ) + c.2 * Complex.I) ::ₘ (toRealWeilRep m).1, (toRealWeilRep m).2) := by
  simp [toRealWeilRep, Multiset.filterMap_cons]
theorem toRealWeilRep_inr (c : ℕ+ × ℝ) (x : ℝ) (m) : toRealWeilRep ((.inr c, x) ::ₘ m)
    = ((toRealWeilRep m).1, (c.1, (x : ℂ) + c.2 * Complex.I) ::ₘ (toRealWeilRep m).2) := by
  simp [toRealWeilRep, Multiset.filterMap_cons]
theorem toRealWeilRep_rec (m) : m = (toRealWeilRep m).1.map (fun c => (.inl (c.1, c.2.im), c.2.re))
    + (toRealWeilRep m).2.map (fun c => (.inr (c.1, c.2.im), c.2.re)) := by
  induction m using Multiset.induction_on with
  | empty => simp [toRealWeilRep]
  | cons a m ih =>
    obtain ⟨c | c, x⟩ := a
    · rw [toRealWeilRep_inl]; simp [← ih]
    · rw [toRealWeilRep_inr]; simp [← ih]
theorem toRealWeilRep_inj {m m'} (h : toRealWeilRep m = toRealWeilRep m') : m = m' := by
  rw [toRealWeilRep_rec m, toRealWeilRep_rec m', h]
theorem smallExp {m : Multiset (RI × ℝ)} (h : ∀ a ∈ m, |a.2| < 1 / 2) : DirichletSeriesPositivity.SmallExp (toRealWeilRep m) := by
  constructor
  · intro c hc
    refine h (.inl (c.1, c.2.im), c.2.re) ?_
    rw [toRealWeilRep_rec m]; exact Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hc))
  · intro c hc
    refine h (.inr (c.1, c.2.im), c.2.re) ?_
    rw [toRealWeilRep_rec m]; exact Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hc))

end SymmetricPowerDeduction
end
section
open Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData
variable {W : AutomorphicData} {F K : TotallyRealSubfield}

theorem holdsCodiscretely_one_sub_ne_zero {p : ℂ → ℂ} (hp : Differentiable ℂ p) (h : HoldsCodiscretely fun s => p s ≠ 0) :
    HoldsCodiscretely fun s => p (1 - s) ≠ 0 := by
  obtain ⟨s, hs⟩ := h.ex
  exact holdsCodiscretely_ne_zero_of_differentiable (hp.comp ((differentiable_const 1).sub differentiable_id)) ⟨1 - s, by simpa using hs⟩

theorem lam_ne {φ : W.Fam K} {P f : ℂ → ℂ} (hP : Differentiable ℂ P) (h0 : P ≠ 0)
    (a : IsLam φ P f) : ∃ s, f s ≠ 0 := by
  obtain ⟨S, x, hx⟩ := a.exists
  have h1 : ∀ᶠ s in 𝓝[≠] ((x + 1 : ℝ) : ℂ), x < s.re :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
  obtain ⟨s, h2, h3⟩ := (h1.and (holdsCodiscretely_ne_zero_of_differentiable hP (ne_ex h0) _)).exists
  obtain ⟨z, a, b⟩ := hx s h2
  exact ⟨s, fun e => mul_ne_zero h3 a.ne (by rw [← b, e, zero_mul])⟩

end SymmetricPowerDeduction
end

import ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Fractions
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Logarithm
noncomputable section
open Filter Topology Function
open scoped Nat
namespace ArtinSoluble.C.Rec.FExp
open Disc
variable {p : ℕ} [Fact p.Prime] {ι X V : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace V] {D : Disc p ι X}
  {g g' W t : X → ℂ_[p]} {f : ι → X → ℂ_[p]} {v : V → X} {Ψ : V → ℂ_[p]}

theorem exp_log (ht : t ∈ D.hol) (h : ∀ x, ‖t x‖ < 1) (m : ℕ) : ∃ U ∈ D.hol, ∃ H ∈ D.hol, (∀ x, t x = 0 → U x = 1) ∧
    (∀ x, P.padicLogarithm (1 + t x) = U x * t x) ∧ 1 + t = t ^ m * H + ∑ n ∈ Finset.range m, (n ! : ℂ_[p])⁻¹ • (U * t) ^ n := by
  have alg {A : Type} [CommRing A] (j : ℚ →+* A) (t : A) (s : ℕ → A) (hs : ∀ M, s M = j (MultiplicativeGroup.lc M) + s (M + 1) * t) :
      t ^ m ∣ 1 + t - ∑ n ∈ Finset.range m, j (n ! : ℚ)⁻¹ * (s 0 * t) ^ n := by
    let π := Ideal.Quotient.mk (.span {t ^ m})
    let _ : Algebra ℚ (A ⧸ Ideal.span {t ^ m}) := (π.comp j).toAlgebra
    have z : π t ^ m = 0 := by rw [← map_pow]; exact Ideal.Quotient.mk_singleton_self _
    have := MultiplicativeGroup.exp_log ⟨m, z⟩ (fun n => π (s n)) fun M => congrArg π (hs M)
    rw [IsNilpotent.exp_eq_sum (k := m) (by rw [mul_pow, z, mul_zero])] at this
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_sum]
    exact this.symm
  have mem (M) : (fun x => MultiplicativeGroup.tail M (t x)) ∈ D.hol := MultiplicativeGroup.series_mem (MultiplicativeGroup.norm_lc M) (fun _ => Subring.mem_top _) ht h
  obtain ⟨H, e⟩ := alg (((Pi.constRingHom X ℂ_[p]).comp (Rat.castHom _)).codRestrict D.hol fun _ => const_mem trivial) ⟨t, ht⟩
    (fun M => ⟨_, mem M⟩) fun M => by ext x; simpa using MultiplicativeGroup.tail_succ (h x) M
  refine ⟨_, mem 0, H, H.2, fun x hx => by rw [MultiplicativeGroup.tail_succ (h x)]; simp [hx, MultiplicativeGroup.lc],
    fun x => by rw [MultiplicativeGroup.padicLog_eq_tail_mul (p := p) (by simpa using h x), add_sub_cancel_left], funext fun x => ?_⟩
  simpa using congrArg (fun y : D.hol => y.1 x) (eq_add_of_sub_eq e)

theorem isRationalFractionData_mul_of_mem_ratOn (h : D.IsRationalFractionData f v Ψ g) (k : g' ∈ D.ratOn (v '' support Ψ)) : D.IsRationalFractionData f v Ψ (g' * g) :=
  { h with rat := mul_mem k h.rat }
theorem isRationalFractionData_hol_mul (h : D.IsRationalFractionData f v Ψ g) (k : g' ∈ D.hol) : D.IsRationalFractionData f v Ψ (g' * g) := isRationalFractionData_mul_of_mem_ratOn h (hol_le_ratOn k)

theorem sum_hol {σ : Type} (s : Finset σ) (c : σ → ℂ_[p]) {u : σ → X → ℂ_[p]} (hu : ∀ i, u i ∈ D.hol) :
    ∑ i ∈ s, c i • u i ∈ D.hol := sum_mem fun i _ => Div.smul_hol _ (hu i)

theorem near_div {u w : ℂ_[p]} (hu : ‖u - 1‖ < 1) (hw : ‖w - 1‖ < 1) : w ≠ 0 ∧ ‖u / w - 1‖ < 1 ∧ P.padicLogarithm (u / w) = P.padicLogarithm u - P.padicLogarithm w := by
  have n : ‖w‖ = 1 := by simpa using MultiplicativeGroup.norm_one_add hw
  have w0 : w ≠ 0 := by rintro rfl; simp at n
  have : ‖u / w - 1‖ < 1 := by simpa [div_sub_one w0, n] using Ser.sub_lt' hu hw
  exact ⟨w0, this, by rw [eq_sub_iff_add_eq, ← MultiplicativeGroup.padicLog_mul_of_norm_sub_one_lt this hw, div_mul_cancel₀ _ w0]⟩

theorem padicLog_prod₃ {σ : Type} (s : Finset σ) {u : σ → ℂ_[p]} (h : ∀ i, ‖u i - 1‖ < 1) :
    ‖∏ i ∈ s, u i - 1‖ < 1 ∧ P.padicLogarithm (∏ i ∈ s, u i) = ∑ i ∈ s, P.padicLogarithm (u i) := by
  induction s using Finset.cons_induction with
  | empty => simp [MultiplicativeGroup.padicLog_eq_tail_mul]
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons, MultiplicativeGroup.padicLog_mul_of_norm_sub_one_lt (h i) ih.1, ih.2, ← sub_add_sub_cancel _ (u i), ← mul_sub_one]
    have n : ‖u i‖ = 1 := by simpa using MultiplicativeGroup.norm_one_add (h i)
    exact ⟨Ser.add_lt' (by simpa [n] using ih.1) (h i), rfl⟩

theorem locConst {w : V → ℂ_[p]} (hw : Continuous w) (lt : ∀ a, ‖w a - 1‖ < 1) (h0 : ∀ a, P.padicLogarithm (w a) = 0) : IsLocallyConstant w := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  have k b := near_div (lt b) (lt a)
  filter_upwards [(((hw.tendsto a).div_const (w a)).sub_const 1).norm.eventually (ge_mem_nhds (a := 1 / 3) (by simp [(k a).1]))] with b hb
  simpa [(k b).2.2, h0, sub_eq_zero, div_eq_one_iff_eq (k a).1] using (MultiplicativeGroup.norm_padicLog_eq hb).symm

theorem isRationalFractionData_locallyConstant_mul (h : D.IsRationalFractionData f v Ψ g) {w : V → ℂ_[p]} (hw : IsLocallyConstant w) : D.IsRationalFractionData f v (w * Ψ) g :=
  ⟨h.zeros, hw.mul h.smooth, h.compact.mul_left, ratOn_mono (Set.image_mono (support_mul_subset_right _ _)) h.rat⟩

end FExp

end ArtinSoluble.C.Rec

import GaussianModel.FormsAsCovers.Boundary.LowerBound.GapForms
import GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.MassComparison

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain.Blocks MeasureTheory Filter Topology Set Real Bars
variable {n k m : ℕ} {c : Chain n} {g : Gap c.fwd.1} {κ r z : ℝ} {w : Euc (Fin g.ℓ ⊕ Fin n)} {j : Fin n} {b : BlurredBall n m}

structure Lifted (g : Gap c.fwd.1) (k : ℕ) extends Bars.Flag n k where
  τ : Fin n → Fin g.ℓ ⊕ Fin n → 𝔸
  mem {i : Fin n} : i < k → τ i ∈ g.H
  pt_eq (i : Fin n) : pt (τ i) = t i

namespace Lifted
variable (F : Lifted g k)

def cr : Euc (Fin g.ℓ ⊕ Fin n) →ₗ[ℝ] Fin n → ℝ := F.equiv.symm.1 ∘ₗ (WithLp.linearEquiv 2 ℝ _).1 ∘ₗ part .inr

theorem cr_real_eq_co_pt (x) : F.cr (real x) = F.co (pt x) := rfl

def Loose (κ : ℝ) : Prop := ∀ w ∈ realPart g.H, ∑ i : {i : Fin n // i < k}, |F.cr w i| * ‖arg (F.τ i)‖ ≤ κ * ‖part .inl w‖

def sum (a : {i : Fin n // i < k} → ℤ) : Fin g.ℓ ⊕ Fin n → 𝔸 := ∑ i, a i • F.τ i

theorem sum_mem (a) : F.sum a ∈ g.H := g.H.sum_mem fun i _ => zsmul_mem (F.mem i.2) _

theorem pt_sum (a) : pt (F.sum a) = F.comb a := by simp only [sum, map_sum, map_zsmul, F.pt_eq, Flag.comb]

variable {F}

namespace Loose
variable (h : F.Loose κ) (le : κ ≤ 2⁻¹)
include h le

theorem reduce (m : w ∈ realPart g.H) : ∃ a, ‖arg (F.sum a + vec w 0)‖ ≤ 2 * ‖part .inl w‖ ∧ pt (F.sum a + vec w 0) ∈ integralVectors₃ n ∧
    ∀ i : Fin n, (i < k → |F.co (pt (F.sum a + vec w 0)) i| ≤ 2⁻¹) ∧ (k ≤ i → F.co (pt (F.sum a + vec w 0)) i = F.cr w i) := by
  refine ⟨fun i => -round (F.cr w i), ?_, ?_, fun i => ?_⟩
  · have (x : ℝ) : |(round x : ℝ)| ≤ 2 * |x| := by have := round_le x 0; simp at this; linarith [abs_sub_abs_le_abs_sub (round x : ℝ) x, abs_sub_comm x (round x)]
    have : ‖arg (F.sum fun i => -round (F.cr w i))‖ ≤ 2 * (2⁻¹ * ‖part .inl w‖) := by
      grw [← le, ← h w m, sum, map_sum, norm_sum_le, Finset.mul_sum]
      gcongr with i; rw [map_zsmul, norm_zsmul ℝ, ← mul_assoc]; gcongr; simpa using this _
    grw [map_add, norm_add_le, show arg (vec w 0) = part .inl w from rfl]; linarith
  · rw [map_add, pt_sum]; exact add_mem (F.comb_int _) (mem_integers_iff₂.2 (zero_mem _))
  simp only [map_add, pt_sum, Pi.add_apply, ← cr_real_eq_co_pt, real_vec]
  exact ⟨fun l => by simpa [F.co_comb _ l, neg_add_eq_sub] using abs_sub_round (F.cr w i), fun l => by rw [F.co_comb' _ l, zero_add]⟩

theorem high (no : Disjoint (points c (g.ρ r)) (triangularExceptionalSet n k)) (m : w ∈ realPart g.H) (l : k ≤ j) : |F.cr w j| * exp r ≤ ‖part .inl w‖ := by
  obtain ⟨i, ki, top⟩ := exists_max_image {i : Fin n | k ≤ i} (|F.cr w ·|) (toFinite _) ⟨j, l⟩
  grw [top j l]
  by_contra! big
  have p : 0 < |F.cr w i| := pos_of_mul_pos_left ((norm_nonneg _).trans_lt big) (exp_pos r).le
  obtain ⟨s, zs, e⟩ : ∃ s > 0, s * |F.cr w i| = 2⁻¹ := ⟨_, by positivity, div_mul_cancel₀ _ p.ne'⟩
  replace m := Submodule.smul_mem _ s m
  obtain ⟨a, small, int, co⟩ := h.reduce le m
  simp only [map_smul, norm_smul, Pi.smul_apply, smul_eq_mul, norm_of_nonneg zs.le] at small co
  have := (F.clean int (no.notMem_of_mem_left (points_gap g (add_mem (F.sum_mem a) ((mem_realPart g.haar.isClosed).1 m)) (by
    grw [small, big, ← mul_assoc s, e]; simp))) (fun j => (lt_or_ge j.1 k).elim (by linarith [(co j).1 ·]) fun l => by
      grw [(co j).2 l, abs_mul, abs_of_pos zs, top j l, e]; norm_num) ki).1
  rw [(co i).2 ki, abs_mul, abs_of_pos zs, e] at this; norm_num at this

theorem eq_zero (first : g.First) {a : {i : Fin n // i < k} → ℝ} (m : ∑ i, a i • real (F.τ i) ∈ realPart g.H) : a = 0 := by
  have e (j : {i : Fin n // i < k}) : F.cr (∑ i, a i • real (F.τ i)) j = a j := by
    simp [cr_real_eq_co_pt, F.pt_eq, fun i : {i : Fin n // i < k} => F.co_t i.2, Pi.single_apply, Subtype.val_inj]
  have one := h _ m
  have two : ‖part .inl (∑ i, a i • real (F.τ i))‖ ≤ ∑ i, |a i| * ‖arg (F.τ i)‖ := by
    rw [map_sum]; exact norm_sum_le_of_le _ fun i _ => (norm_smul (a i) (arg (F.τ i))).le
  simp only [e] at one
  grw [le] at one
  ext j
  rw [← e, first.real_eq_zero _ m (norm_le_zero_iff.1 (by linarith))]; simp

theorem mass (first : g.First) (B : HasForms g.1 b z) (zero : ∀ w ∈ realPart g.H, ∀ j : Fin n, k ≤ j → F.cr w j = 0) (r) :
    .ofReal (exp (-(g.m * log 2)) * z) ≤ g.ball (r + log 2) (Bars.cube n (2 * n)) := by
  have K := (isCompact_cube (n := n) (2 * n)).measurableSet
  have K' := K.preimage (continuous_pt (κ := Fin g.ℓ)).measurable
  have S := IsHaar.measurableSet_sheet (H := g.H)
  rw [ball_eq g K, lifted, withDensity_apply _ K', ← lintegral_indicator K', ENNReal.ofReal_mul (exp_pos _).le, ← B.sheet r, ← lintegral_const_mul' _ _ (by simp), ← lintegral_indicator S]
  generalize e : indicator (M := ENNReal) (pt (κ := Fin g.ℓ) ⁻¹' Bars.cube n (2 * n)) _ = f
  have mf : Measurable f := e ▸ .indicator (by fun_prop) K'
  calc _ ≤ ∫⁻ x, ∑' a, indicator (sheet g.H) (fun y => f (F.sum a + y)) x ∂g.μ := lintegral_mono_ae (g.haar.ae_mem.mono fun x m => ?_)
    _ = ∫⁻ x, ∑' a, ((-F.sum a + ·) ⁻¹' (sheet g.H : Set _)).indicator f x ∂g.μ := by
      rw [lintegral_tsum fun a => (Measurable.indicator (by fun_prop) S).aemeasurable, lintegral_tsum fun a => (mf.indicator (measurable_const_add _ S)).aemeasurable]
      classical exact tsum_congr fun a => .trans (by simp [indicator_apply]) (g.haar.lintegral_add (F.sum_mem a) _)
    _ ≤ _ := lintegral_mono fun x => ?_
  · refine indicator_apply_le' (M := ENNReal) (fun s => ?_) (by simp)
    obtain ⟨a, small, int, co⟩ := h.reduce le (w := real x) s.1
    rw [← (g.haar.mem_sheet first.eq_zero m).1 s, vec_real_finite] at small int co
    refine le_trans ?_ (ENNReal.le_tsum a)
    rw [indicator_of_mem s, ← e, indicator_of_mem (s := pt ⁻¹' Bars.cube n _) ⟨int, F.real_le fun i => (lt_or_ge i.1 k).elim (by linarith [(co i).1 ·]) fun l => by
      rw [(co i).2 l, zero (real x) s.1 i l]; simp⟩, ← ENNReal.ofReal_mul (exp_pos _).le, ← weight_smul, exp_log two_pos]
    simp only [weight, neg_mul]; gcongr; simpa only [norm_smul, norm_two]
  by_cases! some : ∀ a, -F.sum a + x ∉ sheet g.H
  · simp [some]
  obtain ⟨a, m⟩ := some
  refine (tsum_eq_single a fun b ne => indicator_of_notMem (fun s => ne (funext fun i => ?_)) f).trans_le (indicator_le_self ..)
  have : real _ ∈ realPart g.H := (sub_mem m s).1
  simpa [sub_eq_zero] using congrFun (h.eq_zero le first (a := fun i => b i - a i) (by
    simpa only [sub_smul, Finset.sum_sub_distrib, add_sub_add_right_eq_sub, neg_sub_neg, map_sub, sum, map_sum, map_zsmul, Int.cast_smul_eq_zsmul])) i

end Loose

theorem Loose.weak {F : Lifted g n} (h : F.Loose κ) (le : κ ≤ 2⁻¹) (zκ : 0 ≤ κ) (first : g.First) (B : HasForms g.1 b z) : m = n ∧ Weak b (2 * κ) := by
  obtain ⟨X, pos, quad, span⟩ := B.atoms
  choose s hs using fun i : {i : Fin n // i < n} => span _ (F.mem i.2)
  have mem (a) : ∑ i, a i • real (F.τ i.1) - X (Fintype.linearCombination ℝ s a) ∈ realPart g.H := by
    simpa [Fintype.linearCombination_apply, smul_sub] using Submodule.sum_mem _ (t := .univ) fun i _ => Submodule.smul_mem _ (a i) (hs i)
  have inj := (injective_iff_map_eq_zero (Fintype.linearCombination ℝ s)).2 fun a e => h.eq_zero le first (by simpa only [e, map_zero, sub_zero] using mem a)
  obtain rfl := b.rank_le.antisymm (by simpa using LinearMap.finrank_le_finrank_of_injective inj)
  refine ⟨rfl, ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 inj).forall.2 fun a ξ e => ?_⟩
  obtain ⟨w, mw, ew, nw⟩ := B.blur ξ
  replace mem := mem a
  have co (j : {i : Fin m // i < m}) : F.cr (∑ i, a i • real (F.τ i)) j = a j := by simp [cr_real_eq_co_pt, F.pt_eq, F.co_t, Pi.single_apply, Subtype.val_inj]
  have norm : ‖part .inl (∑ i, a i • real (F.τ i))‖ ≤ ∑ i, |a i| * ‖arg (F.τ i)‖ := by
    rw [map_sum]; exact norm_sum_le_of_le _ fun i _ => (norm_smul (a i) (arg (F.τ i))).le
  generalize ∑ i, a i • real (F.τ i.1) = v at *
  generalize Fintype.linearCombination ℝ s a = s at *
  have small := h _ (add_mem mem mw)
  rw [show F.cr (v - X s + w) = F.cr v by simp [cr, pos, e, ew]] at small
  simp only [co, map_add] at small
  have pyth := quad s _ mem
  rw [add_sub_cancel] at pyth
  have : ‖part .inl (v - X s)‖ ≤ ‖part .inl v‖ := le_of_sq_le_sq (by linarith [show 0 ≤ b.quad s from b.q_nonneg.dotProduct_mulVec_nonneg s]) (norm_nonneg _)
  grw [norm_add_le, this, ← norm] at small
  grw [← nw, ← mul_pow, ← show ‖part .inl v‖ ≤ 2 * κ * ‖part .inl w‖ by linarith [mul_le_mul_of_nonneg_right le (norm_nonneg (part .inl v))], pyth]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Lifted

end FormsAsCovers.Boundary.Lower

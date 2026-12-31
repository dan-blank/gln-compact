import GaussianModel.SteinbergForms.FilledFibre.Forms.Basic

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open Maass.Reduction.ValuationRanks.Valuations (diag)

variable {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {s t θ : ℝ}

namespace FilledFibreForms
variable {ι κ : Type} [Finite ι] [Finite κ] {M : K.Mod ι} {a b : Bop K}

theorem len_inf_ball_le (M : K.Mod ι) (s t) : len (M ⊓ ball s) (ball t) ≤ |t - s| * rk (span M) := by
  simpa using len_le_mul_rk (Y := M ⊓ ball s) (Z := ball t) (abs_nonneg (t - s))
    (by simpa using inf_le_of_right_le (ball_le_ball (by linarith [le_abs_self (t - s)])))
@[fun_prop] theorem bdd_len_inf_ball {P : Type} (M : P → K.Mod ι) (s t) : Bdd fun y => len (M y ⊓ ball s) (ball t) :=
  .of_le (fun _ => len_nonneg ..) fun y => len_inf_ball_le (M y) s t

theorem le_ball_iff_len (w : M ≲ ball 0) : M ≤ ball t ↔ ∀ s, len (M ⊓ ball s) (ball t) = 0 := by
  obtain ⟨s, l⟩ := within_ball_iff.1 w
  exact ⟨fun h _ => len_of_le (inf_le_of_left_le h), fun h => (len_eq_zero).1 (inf_eq_left.2 l ▸ h s)⟩

@[fun_prop] theorem bdd_lenIn {P : Type} (a : P → Bop K) (s t) : Bdd fun y => lenIn s t (a y) := bdd_len_inf_ball ..
@[fun_prop] theorem bdd_rank {P : Type} (a : P → Bop K) : Bdd fun y => (a y).rank := Bdd.rk _
@[simp] theorem lenIn_smul (g : Equiv.Perm Site) : lenIn s t (g • a) = lenIn s t a := by rw [lenIn, lenIn, ← len_move g (a.lattice ⊓ _)]; simp
@[simp] theorem lattice_power_mul (t) (a : Bop K) : ((Bop.power K t).1 * a).lattice = twist t a.lattice := by simp [Bop.lattice_mul]
@[simp] theorem rank_power_mul (t) (a : Bop K) : ((Bop.power K t).1 * a).rank = a.rank := by
  simp only [Bop.rank, ← Bop.span_lattice, lattice_power_mul, span_twist]

variable [SteinbergRankThree.Datum]
theorem norm_le_iff_ball : ‖a‖ ≤ (ℓ : ℝ) ^ (s - t) ↔ a.lattice ≤ ball (t - s) := by rw [← neg_sub]; exact Bop.norm_le_iff
theorem diag_le_ball (l : a.lattice ≤ ball s) (m : M ≤ ball t) : (diag ι (Bop.val a)).act M ≤ ball (s + t) :=
  (act_mono _ m).trans (by simpa using Bop.On.act_diag_le (a := a) (on_univ _) (lies_ball (ι := ι) _ t) (Bop.norm_le_iff.2 l))
end FilledFibreForms
open FilledFibreForms

namespace Frames.List
variable [SteinbergRankThree.Datum] {Y : Frames n K} (v : Y.List) {D E F : Divisor n} {a b : Y.Pt → Bop K} {α : Type*}

theorem ae_le : v.mean.ae ≤ Y.large := v.full_le
theorem ae_weight (D) : ∀ᶠ y in v.mean.ae, v.weight y D = v.height D := v.height_eq D
@[simp] theorem weight_add (y) (D E) : v.weight y (D + E) = v.weight y D + v.weight y E := by simp [weight]; ring
@[simp] theorem weight_zero (y) : v.weight y 0 = 0 := by simp [weight]
@[simp] theorem length_perm (g : Equiv.Perm Site) : v.length s t (g • a) = v.length s t a := by simp [length]
@[simp] theorem depth_perm (g : Equiv.Perm Site) : v.depth D θ (g • a) = v.depth D θ a := v.length_perm g
@[simp] theorem rank_perm (g : Equiv.Perm Site) : v.rank (g • a) = v.rank a := by simp [rank]
@[simp] theorem rank_power_mul₂ : v.rank (pw t * a) = v.rank a := by simp [rank]
theorem exists_ae_le (h : a ∈ Y.forms D) : ∃ s, ∀ᶠ y in v.mean.ae, (a y).lattice ≤ ball s := by
  obtain ⟨C, h⟩ := Y.bounded h
  refine ⟨-∑ k, ∑ i, |Divisor.deg D k * v.height (.single (.coord k i) 1)| - (C + v.height D), ?_⟩
  filter_upwards [v.ae_le h, v.ae_le Y.ord_coord, v.ae_weight D, eventually_all.2 fun k => eventually_all.2 fun i => v.ae_weight (.single (.coord k i) 1)] with y h o e c
  have (k : Fin 2) : -(Divisor.deg D k * v.metric k y) ≤ ∑ i, |Divisor.deg D k * v.height (.single (.coord k i) 1)| := by
    obtain ⟨i, z : Y.ord y _ = 0⟩ := (o k).1
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    simpa [← c, weight, Forms.weight, z, Pi.single_apply] using neg_le_abs (Divisor.deg D k * v.metric k y)
  refine norm_le_iff_ball.1 (le_trans h (Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le ?_))
  simp only [weight, Forms.weight, Fin.sum_univ_two] at e ⊢
  linarith [this 0, this 1]

variable {v}
theorem integral_iff : v.Integral D a ↔ v.Vanishes D 0 a := ⟨fun h => ⟨h.1, by simpa using h.2⟩, fun h => ⟨h.1, by simpa using h.2⟩⟩
alias ⟨Integral.vanishes, Vanishes.integral⟩ := integral_iff
namespace Vanishes
theorem of_eq_zero (h : a ∈ Y.forms D) (z : a =ᶠ[Y.large] 0) : v.Vanishes D t a := ⟨h, z.mono fun y e => by rw [e, Pi.zero_apply, norm_zero]; positivity⟩
theorem zero : v.Vanishes D t 0 := of_eq_zero (zero_mem _) .rfl
theorem mono (h : v.Vanishes D t a) (l : s ≤ t) (e : D = E := by first | rfl | abel1) : v.Vanishes E s a :=
  e ▸ ⟨h.1, h.2.mono fun _ h => h.trans (Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le (by linarith))⟩
theorem add (h : v.Vanishes D t a) (k : v.Vanishes D t b) : v.Vanishes D t (a + b) :=
  ⟨add_mem h.1 k.1, (h.2.and k.2).mono fun _ h => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.1 h.2)⟩
theorem neg (h : v.Vanishes D t a) : v.Vanishes D t (-a) := ⟨neg_mem h.1, by simpa using h.2⟩
protected theorem sub (h : v.Vanishes D t a) (k : v.Vanishes D t b) : v.Vanishes D t (a - b) := sub_eq_add_neg a b ▸ h.add k.neg
theorem mul (h : v.Vanishes D s a) (k : v.Vanishes E t b) : v.Vanishes (D + E) (s + t) (a * b) :=
  ⟨Y.mul_mem h.1 k.1, (h.2.and k.2).mono fun _ h => (norm_mul_le_of_le h.1 h.2).trans_eq <| by
    rw [← Real.rpow_add (one_pos.trans Bop.one_lt), weight_add, add_sub_add_comm]⟩
protected theorem perm (h : v.Vanishes D t a) (g : Equiv.Perm Site) : v.Vanishes D t (g • a) := ⟨Y.perm_mem g h.1, by simpa using h.2⟩
theorem ae (h : v.Vanishes D t a) : ∀ᶠ y in v.mean.ae, (a y).lattice ≤ ball (t - v.height D) := by
  filter_upwards [v.ae_le h.2, v.ae_weight D] with y h e using e ▸ norm_le_iff_ball.1 h

end Vanishes

namespace Integral
theorem zero : v.Integral D 0 := Vanishes.zero.integral
theorem const {c : Bop K} (l : ‖c‖ ≤ 1) : v.Integral 0 fun _ => c := ⟨Y.const_mem c, .of_forall (by simp [l])⟩
theorem one : v.Integral 0 1 := const norm_one.le
theorem add (h : v.Integral D a) (k : v.Integral D b) : v.Integral D (a + b) := (h.vanishes.add k.vanishes).integral
theorem neg (h : v.Integral D a) : v.Integral D (-a) := h.vanishes.neg.integral
protected theorem sub (h : v.Integral D a) (k : v.Integral D b) : v.Integral D (a - b) := (h.vanishes.sub k.vanishes).integral
theorem mul (h : v.Integral D a) (k : v.Integral E b) (e : D + E = F := by first | rfl | abel1) : v.Integral F (a * b) :=
  ((h.vanishes.mul k.vanishes).mono (by simp) e).integral
protected theorem perm (h : v.Integral D a) (g : Equiv.Perm Site) : v.Integral D (g • a) := (h.vanishes.perm g).integral
end Integral
end Frames.List

end SteinbergForms.Filling

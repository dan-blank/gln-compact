import GaussianModel.SteinbergForms.FilledFibre.FractionOperators.SmallInMeasure
import GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Main

noncomputable section
namespace SteinbergRankThree.Bop
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {a b c e f : Bop K} {θ ε δ r s t : ℝ} {S T : Set Site} {α : Type*}

def colen (θ : ℝ) (a : Bop K) : ℝ := len (ball 0) (a.lattice ⊔ ball θ)

theorem Deep.colen (h : Deep 0 a) (p : 0 ≤ θ) : a.colen θ = θ - a.len θ := by
  have := len_eq_of_le_left (deep_iff.1 h) (ball θ)
  rw [len_ball_ball p] at this
  simp only [Nat.card_unique, Nat.cast_one, mul_one] at this; rw [Bop.colen, Bop.len]; linarith

theorem exists_proj_rank (c : S.Countable) (l : 0 ≤ r) (u : r ≤ 1) : ∃ e : Bop K, e.On Sᶜ ∧ IsProj e ∧ e.rank = r := by
  obtain ⟨G, -, o, k, -⟩ := exists_hall_matrix_len (K := K) (r := r) Unit c (by simpa) one_pos l
  obtain ⟨e, p, n, i, rfl⟩ := exists_proj_off c o
  exact ⟨e, p, ⟨by simpa, i⟩, k⟩

theorem IsProj.exists_equiv (p : IsProj e) (q : IsProj f) (r : e.rank = f.rank) :
    ∃ v w, Deep 0 v ∧ Deep 0 w ∧ v * w = e ∧ w * v = f ∧ v * f = v ∧ f * w = w := by
  obtain ⟨a, b, h⟩ := exists_act_lat (M := e.lattice) (A := (val f).range) (core_eq_bot e.lattice_within) (by rw [span_lattice]; exact r.symm)
  have l : (a * val f).act (ball 0) = e.lattice := by rw [act_mul, ← h, ← q.lattice]; rfl
  let v : Bop K := .mk (a * val f) ⟨0, l.trans_le (deep_iff.1 p.deep)⟩
  replace l : v.lattice = e.lattice := l
  have i : v * f = v := ext ((mul_assoc ..).trans (congrArg (a * val ·) q.idem))
  have j : e * v = v := mul_eq_of_range_le p.idem (by rw [← span_lattice, l, span_lattice])
  obtain ⟨w, n, k⟩ := lattice_le_iff.1 l.ge
  refine ⟨v, f * w, deep_iff.2 (l ▸ deep_iff.1 p.deep), q.deep.mul (deep_zero_iff.2 n), by rw [← mul_assoc, i, k], ?_, i, by rw [← mul_assoc, q.idem]⟩
  have : v * (w * v) = v := by rw [← mul_assoc, ← k, j]
  exact ext (Lin.Map.ext fun x => b.1 congr(val $this x))

structure Orth (π : α → Bop K) : Prop where
  proj (j) : IsProj (π j)
  mul : Pairwise fun i j => π i * π j = 0

namespace Orth
variable {π z : α → Bop K} (o : Orth π)
include o

protected theorem perm (g : Equiv.Perm Site) : Orth fun j => g • π j := ⟨fun j => (o.proj j).perm g, fun _ _ n => by simp [← smul_mul', o.mul n]⟩

variable [Fintype α]

theorem mul_sum (j) (z : α → Bop K) : π j * ∑ i, π i * z i = π j * z j := by
  rw [Finset.mul_sum, Fintype.sum_eq_single j fun i n => by rw [← mul_assoc, o.mul n.symm, zero_mul], ← mul_assoc, (o.proj j).idem]

theorem sum_mul (j) (z : α → Bop K) : (∑ i, z i * π i) * π j = z j * π j := by
  rw [Finset.sum_mul, Fintype.sum_eq_single j fun i n => by rw [mul_assoc, o.mul n, mul_zero], mul_assoc, (o.proj j).idem]

theorem sum_mul_sum (x z : α → Bop K) : (∑ i, x i * π i) * ∑ i, π i * z i = ∑ i, x i * (π i * z i) := by
  simp only [Finset.sum_mul, mul_assoc, o.mul_sum]

theorem proj_sum : IsProj (∑ j, π j) := ⟨.sum fun j _ => (o.proj j).deep, by simpa using o.sum_mul_sum 1 1⟩

end Orth

structure Copies (k : ℕ) (U e : Bop K) where
  (v w : Fin k → Bop K)
  deep_v (j) : Deep 0 (v j)
  deep_w (j) : Deep 0 (w j)
  v_mul (j) : v j * U = v j
  mul_w (j) : U * w j = w j
  w_mul_v (i j) : w i * v j = if i = j then U else 0
  sum : ∑ j, v j * w j = e

namespace Copies
variable {k : ℕ} {U : Bop K} (C : Copies k U e)

theorem mul_v (j) : e * C.v j = C.v j := by simpa [Finset.sum_mul, mul_assoc, C.w_mul_v, C.v_mul] using congr($C.sum.symm * C.v j)
theorem w_mul (j) : C.w j * e = C.w j := by simpa [Finset.mul_sum, ← mul_assoc, C.w_mul_v, C.mul_w] using congr(C.w j * $C.sum.symm)

protected theorem nonempty (u : IsProj U) (p : IsProj e) (r : e.rank = k * U.rank) : Nonempty (Copies k U e) := by
  induction k generalizing e with
  | zero => exact ⟨![], ![], nofun, nofun, nofun, nofun, nofun, by simpa using (rank_eq_zero.1 (by simpa using r)).symm⟩
  | succ k h =>
    obtain ⟨S, s, o⟩ := e.exists_on
    obtain ⟨c, o', q, t⟩ := exists_proj_rank (K := K) (r := (k + 1)⁻¹) s (by positivity) (inv_le_one_of_one_le₀ (by simp))
    have m := o.commute o' disjoint_compl_right
    obtain ⟨v, w, x, y, vw, wv, vu, uw⟩ := (p.mul q m).exists_equiv u (by rw [o.rank_mul o' disjoint_compl_right, r, t]; push_cast; field_simp)
    obtain ⟨C⟩ := h (p.mul q.compl ((Commute.one_right _).sub_right m)) (by
      rw [o.rank_mul (On.one.sub o') disjoint_compl_right, r, rank_one_sub q.idem, t]; push_cast; field_simp; ring)
    have z : e * c * (e * (1 - c)) = 0 := by rw [m.symm.mul_mul_mul_comm, mul_one_sub, q.idem]; simp
    have z' : e * (1 - c) * (e * c) = 0 := by rw [((Commute.one_right _).sub_right m).symm.mul_mul_mul_comm, one_sub_mul, q.idem]; simp
    have z : w * (e * (1 - c)) = 0 := by rw [← uw, ← wv, mul_assoc w v w, vw, mul_assoc w, z, mul_zero]
    have z' : e * (1 - c) * v = 0 := by rw [← vu, ← wv, ← mul_assoc v w v, vw, ← mul_assoc _ (e * c), z', zero_mul]
    have a (j) : w * C.v j = 0 := by rw [← C.mul_v j, ← mul_assoc, z, zero_mul]
    have b (j) : C.w j * v = 0 := by rw [← C.w_mul j, mul_assoc, z', mul_zero]
    exact ⟨Fin.cons v C.v, Fin.cons w C.w, Fin.cases x C.deep_v, Fin.cases y C.deep_w, Fin.cases vu C.v_mul, Fin.cases uw C.mul_w,
      by simp [Fin.forall_fin_succ, wv, a, b, C.w_mul_v, (Fin.succ_ne_zero _).symm], by simp [Fin.sum_univ_succ, vw, C.sum, ← mul_add]⟩

protected def On (S : Set Site) : Prop := ∀ j, (C.v j).On S ∧ (C.w j).On S

def blow : Bop K →+ Bop K := .mk' (fun a => ∑ j, C.v j * a * C.w j) (by simp [mul_add, add_mul, Finset.sum_add_distrib])

theorem blow_apply (a) : C.blow a = ∑ j, C.v j * a * C.w j := rfl
@[simp] theorem blow_left (a) : C.blow (U * a) = C.blow a := by simp [blow_apply, ← mul_assoc, C.v_mul]
@[simp] theorem blow_right (a) : C.blow (a * U) = C.blow a := by simp [blow_apply, mul_assoc, C.mul_w]
@[simp] theorem blow_one : C.blow 1 = e := by simp [blow_apply, C.sum]
@[simp] theorem blow_self : C.blow U = e := by simpa using C.blow_left 1
variable {C}

theorem On.blow (h : C.On S) (o : a.On S) : (C.blow a).On S := .sum fun j _ => ((h j).1.mul o).mul (h j).2

end Copies
end SteinbergRankThree.Bop

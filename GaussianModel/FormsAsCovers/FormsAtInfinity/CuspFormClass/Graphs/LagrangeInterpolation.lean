import GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Length

namespace FormsAsCovers.Infinity.True.Single

open Finset Filter Topology Real
open Newton (tw)
open FormsAsCovers.Infinity.Norm (Size)
open scoped ContDiff

variable {ι : Type} [Fintype ι] {δ B : ℝ} {node : ι → ℝ} {κ : ι → ℝ → ℝ}

structure IsStencil (δ B : ℝ) (node : ι → ℝ) (κ : ι → ℝ → ℝ) : Prop where
  smooth (i : ι) : ContDiff ℝ ∞ (κ i)
  near (i : ι) (k : ℕ) (t : ℝ) : iteratedDeriv k (κ i) t ≠ 0 → |node i - t| ≤ 2 * δ
  le (k : Fin 3) (t : ℝ) : ∑ i, |iteratedDeriv k (κ i) t| ≤ B / δ ^ k.1
  moment (k r : Fin 3) {t : ℝ} : |t| ≤ 81 → ∑ i, iteratedDeriv k (κ i) t * (node i - t) ^ r.1 = if r = k then r.1.factorial else 0

variable {n d : ℕ} {S : Set (Idx n → ℂ)}

theorem size_sum {J : Type} {v : J → ExteriorFockSpace (Idx n)} {c : J → ℝ} (h : ∀ j, Size S d (v j) (c j)) (t : Finset J) : Size S d (∑ j ∈ t, v j) (∑ j ∈ t, c j) := by
  induction t using Finset.cons_induction with
  | empty => exact .zero
  | cons j _ _ i => rw [sum_cons, sum_cons]; exact (h j).plus i

def corner (node : ι → ℝ) (i : ι × ι) : ℂ := ⟨node i.1, node i.2⟩

noncomputable def gridWeight (κ : ι → ℝ → ℝ) (k l : ℕ) (i : ι × ι) (w : ℂ) : ℝ := iteratedDeriv k (κ i.1) w.re * iteratedDeriv l (κ i.2) w.im

theorem IsStencil.close (h : IsStencil δ B node κ) {k l i w} (ne : gridWeight κ k l i w ≠ 0) : ‖corner node i - w‖ ≤ 4 * δ :=
  (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add (h.near _ _ _ (left_ne_zero_of_mul ne)) (h.near _ _ _ (right_ne_zero_of_mul ne))).trans (by linarith))

theorem IsStencil.size (h : IsStencil δ B node κ) (pos : 0 < δ) (one : δ ≤ 1) {w : ℂ} (small : ‖w‖ ≤ 81) {v : ι × ι → ExteriorFockSpace (Idx n)} {c : Fin 3 → Fin 3 → _} {K} (pK : 0 ≤ K)
    (rest : ∀ i, letI u := corner node i - w; ‖u‖ ≤ 4 * δ → Size S d (v i - ∑ r, ∑ s, ((u.re ^ r.1 * u.im ^ s.1 : ℝ) : ℂ) • c r s) (K * δ ^ 3)) (k l : Fin 3)
    (le : k.1 + l ≤ 2) : Size S d (∑ i, (gridWeight κ k l i w : ℂ) • v i - (k.1.factorial * l.1.factorial : ℂ) • c k l) (B ^ 2 * K * δ) := by
  have moment (r s : Fin 3) : ∑ i, gridWeight κ k l i w * ((corner node i - w).re ^ r.1 * (corner node i - w).im ^ s.1) =
      (if r = k then r.1.factorial else 0 : ℕ) * (if s = l then s.1.factorial else 0 : ℕ) := by
    rw [← h.moment k r ((Complex.abs_re_le_norm w).trans small), ← h.moment l s ((Complex.abs_im_le_norm w).trans small), sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  have total : ∑ i, (gridWeight κ k l i w : ℂ) • ∑ r, ∑ s, (((corner node i - w).re ^ r.1 * (corner node i - w).im ^ s.1 : ℝ) : ℂ) • c r s =
      (k.1.factorial * l.1.factorial : ℂ) • c k l := by
    simp only [smul_sum, sum_comm (s := (univ : Finset (ι × ι))), smul_smul, ← sum_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sum, moment]
    simp [apply_ite Complex.ofReal]
  rw [← total, ← sum_sub_distrib]
  refine (size_sum (c := fun i => |gridWeight κ k l i w| * (K * δ ^ 3)) (fun i => ?_) _).of_le ?_
  · by_cases z : gridWeight κ k l i w = 0
    · simpa [z] using Size.zero
    simpa only [smul_sub, Complex.norm_real] using! (rest i (h.close z)).smul (gridWeight κ k l i w)
  simp only [← sum_mul, gridWeight, abs_mul]
  rw [Fintype.sum_prod_type, ← sum_mul_sum univ univ (fun i => |iteratedDeriv k (κ i) w.re|) fun i => |iteratedDeriv l (κ i) w.im|]
  grw [mul_le_mul (h.le k _) (h.le l _) (by positivity) (le_trans (by positivity) (h.le k w.re)), div_mul_div_comm, ← pow_add, ← sq, ← pow_le_pow_of_le_one pos.le one le]
  exact le_of_eq (by field_simp)

end FormsAsCovers.Infinity.True.Single

import GaussianModel.FiniteCovers.Probes.Flags

noncomputable section
namespace FiniteCoverTheory.Probes
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules MeasureTheory Set Filter

variable {Z : Flow} {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {W : ℕ → α} {n : ℕ} {X Y : α} {f g : ℕ → ℝ}

def piece (W : ℕ → α) (X : α) (i : ℕ) : ℝ := rk (X ⊓ W (i + 1)) - rk (X ⊓ W i)

def surplus (n : ℕ) (f g : ℕ → ℝ) : ℝ := ∑ i ∈ .range n, max (f i - g i) 0

theorem surplus_triangle (n) (f g h : ℕ → ℝ) : surplus n f h ≤ surplus n f g + surplus n g h := by
  simp only [surplus, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ => by grind

theorem surplus_le {e : ℕ → ℝ} (p : ∀ i, 0 ≤ e i) (l : ∀ i, f i - g i ≤ e i) : surplus n f g ≤ ∑ i ∈ .range n, e i :=
  Finset.sum_le_sum fun i _ => max_le (l i) (p i)

theorem sum_abs_sub (e : ∑ i ∈ .range n, f i = ∑ i ∈ .range n, g i) : ∑ i ∈ .range n, |g i - f i| = 2 * surplus n f g := by
  have a (i) : |g i - f i| = 2 * max (f i - g i) 0 + (g i - f i) := by grind
  simp only [a, Finset.sum_add_distrib, Finset.sum_sub_distrib, e, sub_self, add_zero, surplus, Finset.mul_sum]

theorem sum_piece (a : W 0 = ⊥) (b : W n = ⊤) (X : α) : ∑ i ∈ .range n, piece W X i = rk X :=
  (Finset.sum_range_sub (fun i => rk (X ⊓ W i)) n).trans (by simp [a, b])

theorem piece_mono (m : Monotone W) (l : X ≤ Y) (i) : piece W X i ≤ piece W Y i := by
  simp only [piece]; linarith [rectangle l (m i.le_succ)]

theorem piece_eq (m : Monotone W) (X i) : piece W X i = exc (X ⊓ W (i + 1)) (W i) := by rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (m i.le_succ)]; rfl

theorem surplus_piece_le (m : Monotone W) (a : W 0 = ⊥) (b : W n = ⊤) (X Y : α) : surplus n (piece W X) (piece W Y) ≤ exc X Y :=
  (surplus_le (e := fun i => piece W (X ⊔ Y) i - piece W Y i) (fun i => sub_nonneg.2 (piece_mono m le_sup_right i))
    fun i => sub_le_sub_right (piece_mono m le_sup_left i) _).trans_eq (by rw [Finset.sum_sub_distrib, sum_piece a b, sum_piece a b, exc])

theorem sum_abs_le {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {u : ι → ℝ} {g : ℝ → ℝ} {v : ℝ} (h : ∀ i, Integrates (f i) (u i)) (k : Integrates g v)
    (l : ∀ t, ∑ i ∈ s, |f i t| ≤ g t) : ∑ i ∈ s, |u i| ≤ v :=
  (Finset.sum_le_sum fun i _ => (h i).2 ▸ abs_integral_le_integral_abs).trans ((Integrates.sum s fun i => ⟨(h i).1.abs, rfl⟩).le k l)

theorem integrates_Ioc {a b : ℝ} (l : a ≤ b) (c : ℝ) : Integrates ((Ioc a b).indicator fun _ => c) ((b - a) * c) :=
  ⟨(integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc, by simp [l]⟩

theorem integrates_rk_shift (y : GaussianFoundations.Flag α) (c : ℝ) : Integrates (fun t => rk (y t) - rk (y (t + c))) (rk (⊤ : α) * c) :=
  (integrates_rk_sub y (y.shift (-c))).congr (by simp) (by simp)

variable {K : (Z → ℝ) → α} {ψ : Z → ℝ} {w : ℝ} {P : α → Prop} {τ : Z → GaussianFoundations.Flag α}

end FiniteCoverTheory.Probes

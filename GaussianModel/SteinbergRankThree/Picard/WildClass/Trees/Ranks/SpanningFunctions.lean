import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.TaylorExpansion
import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.TreeOrderMeasure

noncomputable section

namespace SteinbergRankThree.Lam.Rooted

open Half Function Finset Filter Shear
open Upper (pull fac wt isFn_pull isFn_fac pull_sub pull_pull pull_one nnnorm_fac wt_eq_one mem_of_spread canon_eq_one)
open scoped NNReal

variable [Datum] {ι : Type} (F : Rooted ι) {𝕜 : Coef} {f g : (ι → Hs) → Cl} {a a' n : ι → ℕ} {R : ℕ} {B : ℝ≥0} {z : ι → Hs} {b : ι}
  {m k : ι → GL (Fin 3) ℚ_[ℓ]}

def base (m : ι → GL (Fin 3) ℚ_[ℓ]) (b : ι) (z : ι → Hs) : Hs := (m b * (m (F.up b))⁻¹) • z (F.up b)

@[simp] theorem base_one : F.base 1 b z = z (F.up b) := by simp [base]

theorem free_base [DecidableEq ι] (n : b ≠ F.root) : Free b (F.base m b) := fun _ _ => by simp [base, F.up_ne n]

variable [Fintype ι]

theorem isFn_base (m b) : IsFn 𝕜 (F.base m b) := by unfold base; is_fn

variable [DecidableEq ι]

theorem sorted (m) : Sorted (F.base m) F.order := by
  have r (b) := (F.mem_order (b := b)).1
  have s := F.pairwise_order
  generalize F.order = l at *
  induction s with
  | nil => exact .nil
  | cons k _ i => exact .cons (F.free_base (r _ (.head _))) (fun c m => by simp [Free, base, k c m]) (i (by grind))

def poly (a : ι → ℕ) : ((ι → Hs) → Cl) → (ι → Hs) → Cl := expand (F.base 1) a F.order

theorem isFn_poly (h : IsFn 𝕜 f) (a) : IsFn 𝕜 (F.poly a f) := (isLinear_expand (F.isFn_base 1) ..).isFn h

variable (𝕜) in
def Flat (a : ι → ℕ) (m : ι → GL (Fin 3) ℚ_[ℓ]) (f : (ι → Hs) → Cl) : Prop := Shear.Flat 𝕜 (F.base m) a F.order f

variable {F} in
theorem Flat.subst (e : F.Flat 𝕜 a (k * m) f) (i : IsFn 𝕜 g) : F.Flat 𝕜 a m fun z => g z * f (k • z) :=
  Shear.Flat.subst e i k (by simp [base, mul_smul])

variable {F} in
theorem Flat.mono (e : F.Flat 𝕜 a m f) (l : a' ≤ a) (k : GL (Fin 3) ℚ_[ℓ]) : F.Flat 𝕜 a' (m * fun _ => k) f := by
  rw [Flat, show F.base (m * fun _ => k) = F.base m by unfold base; simp [mul_smul]]; exact Shear.Flat.mono e l (.refl _)

variable {F} in
theorem Flat.expand (e : F.Flat 𝕜 a m f) : expand (F.base m) a F.order f = 0 := (F.sorted m).expand_eq_zero (F.isFn_base m) e

theorem flat_sub (h : IsFn 𝕜 f) (a n m) : F.Flat 𝕜 a m (f - pull n m⁻¹ (F.poly a (pull n m f))) := by
  have : F.Flat 𝕜 a m (pull n m⁻¹ _) := Flat.subst (f := pull n m f - F.poly a (pull n m f))
    (by rw [inv_mul_cancel]; exact Shear.flat_sub (F.isFn_base 1) (fun _ => (F.sorted 1).free) (isFn_pull h n m)) (isFn_fac _ _)
  rwa [pull_sub, pull_pull, mul_inv_cancel, pull_one] at this

theorem term_le (m : z ∈ region _ 0) (d : Idx a F.order) : ‖term (F.base 1) d z‖₊ ≤ 1 := by
  simpa using Shear.term_le (φ := F.base 1) m (by simp [mem_region_pi.1 m _]) d

theorem coef_le (h : IsFn 𝕜 f) {x : Hs} (m : x ∈ region Hs R) (l : ∀ z : ι → Hs, (∀ b, spread x (z b) = 1) → ‖f z‖₊ ≤ B) (d : Idx a F.order) :
    ‖coef (F.base 1) d f fun _ => x‖₊ ≤ ℓ ^ (R * ∑ b ∈ F.edges, a b) * B :=
  F.sum_order a ▸ Shear.coef_le (F.isFn_base 1) (Y := {y | spread x y = 1})
    (fun _ e => mem_region_iff_height.2 (height_congr e ▸ mem_region_iff_height.1 m))
    (fun _ a _ b => spread_eq_one.2 fun v => (spread_eq_one.1 a v).trans (spread_eq_one.1 b v)) (by simp +contextual) h l d (by simp)

theorem poly_apply (z) : F.poly a f z = ∑ d : Idx a F.order, coef (F.base 1) d f (fun _ => z F.root) * term (F.base 1) d z :=
  (Finset.sum_apply ..).trans (sum_congr rfl fun d _ => congrArg (· * _) ((F.sorted 1).coef_congr d f (by simp)))

theorem poly_le (h : IsFn 𝕜 f) (l : ∀ z ∈ region _ 0, ‖f z‖₊ ≤ B) (m : z ∈ region _ 0) (a) : ‖F.poly a f z‖₊ ≤ B := by
  have k := mem_region_pi.1 m F.root
  refine F.poly_apply z ▸ IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d _ => ?_
  simpa using mul_le_mul' (F.coef_le h k (fun y e => l y (mem_of_spread (mem_region_pi.2 fun _ => k) e)) d) (F.term_le m d)

end SteinbergRankThree.Lam.Rooted

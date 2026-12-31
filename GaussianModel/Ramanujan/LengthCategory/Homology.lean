import GaussianModel.Ramanujan.LengthCategory.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.SuccPred
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Order.Field.Power
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits

def altSum (a : ℤ → ℝ) : ℝ := ∑ᶠ j, (-1) ^ j * a j

section
variable {a b c : ℤ → ℝ}

theorem altSum_eq_sum {s : Finset ℤ} (h : ∀ j ∉ s, a j = 0) : altSum a = ∑ j ∈ s, (-1) ^ j * a j :=
  finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 fun j hj => by simp [h j hj])

theorem altSum_add (ha : a.support.Finite) (hb : b.support.Finite) : altSum (fun j => a j + b j) = altSum a + altSum b := by
  simp only [altSum, mul_add]
  exact finsum_add_distrib (ha.subset (Function.support_mul_subset_right ..)) (hb.subset (Function.support_mul_subset_right ..))

theorem altSum_const_mul (r : ℝ) (a : ℤ → ℝ) : altSum (fun j => r * a j) = r * altSum a := by
  simp only [altSum, mul_finsum, mul_left_comm]

theorem altSum_shift (a : ℤ → ℝ) (n : ℤ) : altSum (fun j => a (j + n)) = (-1) ^ n * altSum a := by
  rw [altSum, altSum, ← finsum_comp_equiv (Equiv.addRight n) (f := fun j => (-1) ^ j * a j), mul_finsum]
  refine finsum_congr fun j => ?_
  have : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by simp [← mul_zpow]
  rw [Equiv.coe_addRight, zpow_add₀ (by simp)]; linear_combination -((-1) ^ j * a (j + n)) * this

theorem abs_altSum_le (ha : a.support.Finite) (h : ∀ j, 0 ≤ a j) : |altSum a| ≤ ∑ᶠ j, a j := by
  rw [altSum_eq_sum (s := ha.toFinset) (by simp), finsum_eq_sum a ha]
  exact (Finset.abs_sum_le_sum_abs ..).trans (by simp [abs_of_nonneg (h _), abs_neg_one_zpow])

def LongExact (a b c : ℤ → ℝ) : Prop :=
  ∃ x y z : ℤ → ℝ, ∀ j, 0 ≤ x j ∧ 0 ≤ y j ∧ 0 ≤ z j ∧ a (j + 1) = z j + x (j + 1) ∧ b j = x j + y j ∧ c j = y j + z j

namespace LongExact

theorem rotate (h : LongExact a b c) : LongExact b c fun j => a (j + 1) := by
  obtain ⟨x, y, z, h⟩ := h
  exact ⟨y, z, fun j => x (j + 1), fun j => by have := h j; have := h (j + 1); tauto⟩

theorem le₂ (h : LongExact a b c) (j : ℤ) : 0 ≤ b j ∧ b j ≤ a j + c j := by
  obtain ⟨x, y, z, h⟩ := h
  have := h j; have := h (j - 1); rw [sub_add_cancel] at this; grind

theorem le₃ (h : LongExact a b c) (j : ℤ) : 0 ≤ c j ∧ c j ≤ b j + a (j + 1) := h.rotate.le₂ j
theorem finite₂ (h : LongExact a b c) (ha : a.support.Finite) (hc : c.support.Finite) : b.support.Finite :=
  (ha.union hc).subset fun j => by have := h.le₂ j; simp only [Function.mem_support, Set.mem_union]; grind

theorem altSum_eq (h : LongExact a b c) (ha : a.support.Finite) (hc : c.support.Finite) : altSum b = altSum a + altSum c := by
  have hb := h.finite₂ ha hc
  obtain ⟨x, y, z, h⟩ := h
  have hx : x.support.Finite := hb.subset fun j => by have := h j; simp only [Function.mem_support]; clear h; grind
  have hy : y.support.Finite := hb.subset fun j => by have := h j; simp only [Function.mem_support]; clear h; grind
  have hz : z.support.Finite := hc.subset fun j => by have := h j; simp only [Function.mem_support]; clear h; grind
  have := altSum_shift a 1
  rw [funext fun j => (h j).2.2.2.1, altSum_add (b := fun j => x (j + 1)) hz (hx.preimage (add_left_injective 1).injOn), altSum_shift] at this
  rw [funext fun j => (h j).2.2.2.2.1, funext fun j => (h j).2.2.2.2.2, altSum_add hx hy, altSum_add hy hz]
  linarith

end LongExact
end

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] {W X Y Z : C} {ι : Type*} {s : ComplexShape ι}

namespace IsAdditive
variable {ν : C → ℝ} (h : IsAdditive ν)
include h

theorem of_exact {S : ShortComplex C} (e : S.Exact) : ν S.X₂ = ν (image S.f) + ν (image S.g) := by
  linarith [h.homology S, h.of_isZero (S.exact_iff_isZero_homology.1 e)]

variable (p : ∀ X, 0 ≤ ν X)
include p

end IsAdditive

variable [SemiLength C] [SemiLength D]

theorem rank_le_of_mono {f : W ⟶ X} {g : Y ⟶ Z} (a : W ⟶ Y) (b : X ⟶ Z) [Mono b] (w : f ≫ b = a ≫ g) : rank f ≤ rank g := by
  rw [← rank_comp_mono f b, w]; exact rank_comp_le_right ..

theorem rank_τ₁_add_τ₃_le {S T : ShortComplex C} (φ : S ⟶ T) [Epi S.g] [Mono T.f] : rank φ.τ₁ + rank φ.τ₃ ≤ rank φ.τ₂ := by
  simpa [← φ.comm₁₂, φ.comm₂₃] using rank_frobenius S.f φ.τ₂ T.g

section
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {c : ℝ} [Scales F c]

theorem len_homology_map (S : ShortComplex C) : len (S.map F).homology = c * len S.homology := by
  rw [len_congr (S.mapHomologyIso F), len_obj F]

end

def isoError (f : X ⟶ Y) : ℝ := len (kernel f) + len (cokernel f)

theorem isoError_eq (f : X ⟶ Y) : isoError f = len X + len Y - 2 * rank f := by rw [isoError, len_kernel, len_cokernel]; ring
@[simp] theorem isoError_nonneg (f : X ⟶ Y) : 0 ≤ isoError f := add_nonneg (len_nonneg _) (len_nonneg _)
@[simp] theorem isoError_of_isIso (f : X ⟶ Y) [IsIso f] : isoError f = 0 := by linarith [isoError_eq f, rank_of_mono f, rank_of_epi f]

theorem abs_len_sub_le (f : X ⟶ Y) : |len X - len Y| ≤ isoError f := by
  rw [isoError_eq, abs_le]; constructor <;> linarith [rank_le_src f, rank_le_tgt f]

theorem isoError_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) : isoError (f ≫ g) ≤ isoError f + isoError g := by
  simp only [isoError_eq]; linarith [rank_sylvester f g]

theorem isoError_left_le (f : X ⟶ Y) (g : Y ⟶ Z) : isoError f ≤ isoError (f ≫ g) + isoError g := by
  simp only [isoError_eq]; linarith [rank_comp_le_left f g, rank_le_tgt g]

theorem isoError_right_le (f : X ⟶ Y) (g : Y ⟶ Z) : isoError g ≤ isoError (f ≫ g) + isoError f := by
  simp only [isoError_eq]; linarith [rank_comp_le_right f g, rank_le_src f]

theorem isoError_le_add_rank (f g : X ⟶ Y) : isoError f ≤ isoError g + 2 * rank (f - g) := by
  simp only [isoError_eq]; linarith [(abs_le.1 (abs_rank_sub_le f g)).1]

@[simp] theorem isoError_biprod_map (f : W ⟶ X) (g : Y ⟶ Z) : isoError (biprod.map f g) = isoError f + isoError g := by
  simp only [isoError_eq, len_biprod, rank_biprod_map]; ring

theorem isoError_map (F : C ⥤ D) [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] {c : ℝ} [Scales F c] (f : X ⟶ Y) :
    isoError (F.map f) = c * isoError f := by simp only [isoError_eq, rank_map F, len_obj F]; ring

theorem isoError_eq_zero_iff {C : Type*} [Category C] [Abelian C] [Length C] {X Y : C} {f : X ⟶ Y} : isoError f = 0 ↔ IsIso f :=
  ⟨fun h => (isIso_iff_rank f).2 (by constructor <;> linarith [isoError_eq f, rank_le_src f, rank_le_tgt f]), fun _ => by simp⟩

end RamanujanBound

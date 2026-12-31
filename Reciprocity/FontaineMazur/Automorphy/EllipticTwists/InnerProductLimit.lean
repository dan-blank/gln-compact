import Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Means

noncomputable section

open NumberField Filter
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.EllipticTwists

open Completion Completion.Descent Character Character.Euler

theorem primeMean_of_obtuse {X : Type} {T : ℕ → Finset X} {c : X → ℝ} {w : ℕ → X → ℝ} {u : ℕ → ℝ} {A B m : ℝ} {I : Set ℕ} (many : I.Infinite)
    (hc : MeanLE (fun p => ∑ z ∈ T p, c z ^ 2) A) (hw : ∀ j k, MeanLE (fun p => ∑ z ∈ T p, w j z * w k z) (if j = k then B else 0))
    (mean : ∀ k ∈ I, PrimeMean (fun p => u p + ∑ z ∈ T p, c z * w k z) m) : PrimeMean u m := primeMean_of_near fun δ pos => by
  obtain ⟨n, small, hn⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (A + B)).eventually_le_const pos).and (eventually_gt_atTop 0)).exists
  obtain ⟨J, sub, card⟩ := many.exists_subset_card_eq (n ^ 2)
  refine ⟨fun p => u p + ((n : ℝ) ^ 3)⁻¹ * ∑ z ∈ T p, n * c z * ∑ k ∈ J, w k z, ?_, ?_⟩
  · have all := (PrimeMean.sum J fun k hk => mean k (sub hk)).const_mul ((n : ℝ) ^ 2)⁻¹
    rw [Finset.sum_const, card, nsmul_eq_mul, Nat.cast_pow, inv_mul_cancel_left₀ (by positivity)] at all
    refine all.congr (.of_forall fun p _ => ?_)
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Finset.sum_const, card, nsmul_eq_mul, Nat.cast_pow, mul_assoc, ← Finset.mul_sum]
    field_simp
  refine (((hc.const_mul (sq_nonneg (n : ℝ))).add (.sum J fun j => .sum J (hw j))).const_mul (c := ((n : ℝ) ^ 3)⁻¹) (by positivity)).mono
    (.of_forall fun p _ => ?_) (le_of_eq_of_le ?_ small)
  · rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    gcongr
    simp only [Finset.sum_comm (s := J) (t := T p), ← Finset.sum_mul_sum]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun z _ => abs_le.2 ?_)
    constructor <;> nlinarith [sq_nonneg (n * c z + ∑ k ∈ J, w k z), sq_nonneg (n * c z - ∑ k ∈ J, w k z)]
  · simp [card]
    field_simp

variable {F : Type} [Field F] [NumberField F]

end FontaineMazurTheory.Automorphy.EllipticTwists

module
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.TypicalMonomialsLemmas

@[expose] public section

noncomputable section
open scoped ENNReal

namespace AbcNumberFields.SharpDiscriminant.Aux.TypicalCount

variable (p : ℕ) [Fact p.Prime]

open Classical in
def massTerm {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (wW p) b else 0

theorem jetMass_eq_tsum {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    jetMass p x A = ∑' b, massTerm p x A b := rfl

theorem jetWeight_ne_zero {s m : ℕ} (v : Fin s × Fin m) : wW p v ≠ 0 := by
  simp [wW, (Fact.out : p.Prime).ne_zero]

theorem finite_weight_le {s m : ℕ} (w : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (wW p) b ≤ w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin s × Fin m => Set.Iic w) fun _ => Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro b hb
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  intro v
  exact (Finsupp.le_weight _ (jetWeight_ne_zero p v) b).trans hb

theorem tsum_count_weight_le {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * count {b | Finsupp.weight (wW p) b ≤ w ∧ A b} = jetMass p x A * (1 - x)⁻¹ := by
  simp only [count, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, jetMass_eq_tsum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · rw [massTerm, if_pos hA, ← tsum_ite_le_pow_eq]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (wW p) b ≤ w <;> simp [Set.indicator_apply, h, hA]
  · simp [massTerm, Set.indicator_apply, hA]

end AbcNumberFields.SharpDiscriminant.Aux.TypicalCount

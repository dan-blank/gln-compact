import AbcConjecture.NumberFields.Plan.Part01
import AbcConjecture.NumberFields.Statement.Explicit
import AbcConjecture.NumberFields.TowerBound.Bounds
import AbcConjecture.NumberFields.Effective.Homogenization.ShapeSize
import AbcConjecture.NumberFields.Effective.Homogenization.HomogenizationLaws
import AbcConjecture.NumberFields.Effective.Homogenization.SubstitutionLaws
import AbcConjecture.NumberFields.Effective.Homogenization.InverseSeriesComponents
import AbcConjecture.NumberFields.Effective.Homogenization.WittProductBihomogeneous
import AbcConjecture.NumberFields.Effective.Homogenization.RelationSubstitution
import AbcConjecture.NumberFields.Effective.Homogenization.RelationHomogeneity
import AbcConjecture.NumberFields.Effective.Homogenization.RelationTransfer
import AbcConjecture.NumberFields.Effective.Homogenization.DegreeOneRelationTerms
import AbcConjecture.NumberFields.Effective.Homogenization.PlaceTerms
import AbcConjecture.NumberFields.Effective.Homogenization.DecompositionOfOne
import AbcConjecture.NumberFields.Effective.Homogenization.KillTransferEnd
import AbcConjecture.NumberFields.Effective.Homogenization.KillTransfer

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.Tower
open E AbcFoundations MvPolynomial
open E.Homog

theorem card_homog_le {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n) (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (Tw' ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (Rl' κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ kH k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have h28 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have haa : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have hak2 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have hsφ : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have hk8 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [kH, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end AbcNumberFields.Tower

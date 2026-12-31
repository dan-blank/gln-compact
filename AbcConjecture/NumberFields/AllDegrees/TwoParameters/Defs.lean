import AbcConjecture.NumberFields.AllDegrees.Calculus
import AbcConjecture.NumberFields.AllDegrees.Lattice
import AbcConjecture.NumberFields.BinaryForm.Defs
import AbcConjecture.NumberFields.FieldSide.Statements
import AbcConjecture.NumberFields.AllDegrees.SlopeLawStatements
import AbcConjecture.NumberFields.TowerBound.Bounds
import AbcConjecture.NumberFields.SharpBound.Main

namespace AbcNumberFields.DegreeFree.Two
open E BinaryForm
def slopeExp (n : ℕ) : ℕ := 12000 * n * (E.LiftsS.linearOrder n * 530) ^ 2
def slopeFactor (n m : ℕ) : ℕ := (200 * m ^ 3) ^ slopeExp n
def machineFactor (n a k : ℕ) : ℕ := slopeFactor n (2 * k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * k ^ 4))
def localFactor (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (Sharp.templateSize a a n k) + 1) * Sharp.templateSize a a n k
def calculusFactor (n a : ℕ) : ℕ → ℕ := balanceBound (Tower.homogBound (localFactor n (machineFactor n)) (3 * a))
end AbcNumberFields.DegreeFree.Two

noncomputable section
namespace AbcNumberFields.DegreeFree.Two
open NumberField Module
def level (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ := C * ((1 + Real.log (finrank ℚ F)) ^ E + logRootDisc F)
def HoldsBelow (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ → ℕ → ℕ → ℕ → ℝ → Prop)
    (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ), Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → level E (B k) F ≤ J → P F ι κ n s k (B k) J
def MachineBelow (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : Template) (J : ℝ), T.IsWellFormedTemplate → OnePlace T → (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → level E (B T.k) F ≤ J → HoldsAdic F T (B T.k) J

theorem levelLaws (E : ℕ) (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDisc F ∧
    (∀ C C' : ℕ, C ≤ C' → level E C F ≤ level E C' F) ∧ (∀ C : ℕ, (C : ℝ) ≤ level E C F) ∧
    (∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDisc F) ≤ level E C F) ∧
    ∀ C : ℕ, 0 ≤ level E C F := by
  have hD : 0 ≤ logRootDisc F := div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)
  have hL : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have low : ∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDisc F) ≤ level E C F := fun C c h => by
    rw [level]
    gcongr
  refine ⟨hD, fun C C' h => ?_, fun C => le_trans ?_ (low C 0 E.zero_le), low, fun C => ?_⟩
  · unfold level
    gcongr
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [pow_zero (1 + Real.log (finrank ℚ F))])
  · unfold level
    positivity

end AbcNumberFields.DegreeFree.Two

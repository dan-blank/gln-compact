import AbcConjecture.NumberFields.AllDegrees.TwoParameters.WittPointRules
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.AdicCalculus
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Homogenisation
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.BalancedPlaces
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.RelationSize
import AbcConjecture.NumberFields.BinaryForm.Certificate.ExponentsStatement
import AbcConjecture.NumberFields.BinaryForm.Certificate.ClassStatement
import AbcConjecture.NumberFields.BinaryForm.Certificate.AuxiliaryPolynomialStatement
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.StagesStatement
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.FirstStage
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.HighPart
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorLowPartDegree
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.FirstStageOneCopy
import Mathlib.RingTheory.Coprime.Lemmas
import AbcConjecture.NumberFields.SharpDiscriminant.ExplicitBounds.WittHenselJets
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.ClearDenominator
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TeichmullerScaling
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.BetaSideDegrees
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.Statement
import AbcConjecture.NumberFields.BinaryForm.NumberField.Assembly
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.BalancedElement
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.SmallRemainder

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Two
open NumberField Module MvPolynomial BinaryForm BinaryForm.Cert

theorem one_le_slopeExp {n : ℕ} (hn : 0 < n) : 1 ≤ slopeExp n :=
  Nat.mul_pos (by omega) (pow_pos (by unfold E.LiftsS.linearOrder; omega) 2)

variable (slope : SlopeLaws)
include slope

theorem calcOneBelow_calculusFactor {n a : ℕ} (hn : 0 < n) (hna : n ≤ a) :
    HoldsBelow (fun F _ _ ι κ _ _ => CalcOne F ι κ) (slopeExp n) n a (calculusFactor n a) :=
  have sq : ∀ {b c : ℕ}, n ≤ b → n ≤ (c + 1) * b ^ 2 := fun h =>
    h.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have h₃ : n ≤ 3 * a := by omega
  calcOneBelow (one_le_slopeExp hn) balancedElement hn hna
    (calcBalancedBelow (one_le_slopeExp hn) smallRemainder hn h₃
      (BlockC.Gridded.Over.calcAdicBelow hn (sq h₃) (machineBelow slope (sq (sq h₃)))))

end AbcNumberFields.DegreeFree.Two

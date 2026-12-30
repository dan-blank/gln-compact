module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaCone.GeometricallyIntegral
public import AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Defs
public import AbcConjecture.NumberFields.Preliminaries.SpreadingOut.IntegralFibres
public import AbcConjecture.NumberFields.Preliminaries.SpreadingOut.GenericRegular
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial
open scoped TensorProduct Pointwise

variable {g M : ℕ}

namespace ThetaPresentation

variable (P : ThetaPresentation g M)

private theorem isPrime_ideal : P.ideal.IsPrime := RingHom.ker_isPrime _

attribute [local instance] isPrime_ideal

private def toField : P.quot →ₐ[ℤ] BaseField g :=
  Ideal.Quotient.liftₐ P.ideal (aeval P.allGen) fun G hG => (P.mem_ideal_iff G).1 hG

private instance charZero_baseField : CharZero (BaseField g) := algebraRat.charZero _

private instance charZero_quot : CharZero P.quot :=
  charZero_of_injective_algebraMap (R := ℤ) fun a b h => by
    have := congrArg P.toField h
    rwa [AlgHom.commutes, AlgHom.commutes, algebraMap_int_eq, eq_intCast, eq_intCast, Int.cast_inj] at this

end ThetaPresentation

end AbcNumberFields.ThetaHeights

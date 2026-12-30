module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaCone.GeometricallyIntegral
public import AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Defs
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Polynomial.IntegralNormalization
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.FiniteType
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Data.Finsupp.PWO
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Groebner
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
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

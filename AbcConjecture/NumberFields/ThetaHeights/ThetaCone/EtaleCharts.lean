module
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Presentation
public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

namespace ThetaPresentation

variable (P : ThetaPresentation g M)

abbrev quot : Type := MvPolynomial P.Index ℤ ⧸ P.ideal

theorem mem_ideal_iff (G : MvPolynomial P.Index ℤ) : G ∈ P.ideal ↔ aeval P.allGen G = 0 :=
  RingHom.mem_ker

end ThetaPresentation

end AbcNumberFields.ThetaHeights

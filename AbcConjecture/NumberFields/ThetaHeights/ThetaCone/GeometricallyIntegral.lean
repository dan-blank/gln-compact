module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaCone.EtaleCharts
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial
open scoped TensorProduct

variable {g M : ℕ}

abbrev ThetaPresentation.rootRing (P : ThetaPresentation g M) : Subalgebra ℤ P.quot :=
  Algebra.adjoin ℤ {Ideal.Quotient.mk P.ideal (X (Sum.inr P.root))}

namespace ThetaPresentation

variable (P : ThetaPresentation g M)

instance : P.ideal.IsPrime := RingHom.ker_isPrime (aeval P.allGen : MvPolynomial P.Index ℤ →ₐ[ℤ] BaseField g)

end ThetaPresentation

end AbcNumberFields.ThetaHeights

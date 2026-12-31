module
public import AbcConjecture.NumberFields.Syzygy.AlgebraicFunctionRings
public import AbcConjecture.NumberFields.ThetaHeights.GradedThetaFamily.Base
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Ideal.Cotangent
public import AbcConjecture.NumberFields.Preliminaries.Projective.Localisation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Algebra.Polynomial.Laurent
public import AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Presentation
public import Mathlib.Analysis.Complex.TaylorSeries
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Conjugate
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.Statement
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.FaltingsHeightExplicit

open MvPolynomial Matrix

def SiegelReductionAt (g : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, IsReducedPoint c (symplecticAction γ τ)

def SiegelReductionWith (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ SiegelReductionAt g (c g)

end AbcNumberFields.ThetaHeights.FaltingsHeightExplicit

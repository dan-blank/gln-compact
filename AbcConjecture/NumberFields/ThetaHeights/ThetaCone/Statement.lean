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
public import AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.ZeroSectionValues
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
public import AbcConjecture.NumberFields.ThetaHeights.Statements.FaltingsHeight

@[expose] public section

noncomputable section
namespace AbcNumberFields.ThetaHeights.ThetaConeExplicit
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.Syzygy AbcNumberFields.Projective Fintype
open scoped Nat

variable {g M : ℕ}

def IsPair (P : ThetaPresentation g M) (σ₀ : Characteristic g 2 → Characteristic g M)
    (n₂ : (Characteristic g 2 → Characteristic g M) → ℤ) : Prop :=
  IsParityTransversal σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → IsParityTransversal σ) ∧ (transversalElement M σ₀).1 ≠ 0 ∧
    chiCombinationForm M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : BaseField g) = algebraMap (BaseRing g) (BaseField g) (transversalElement M σ₀).1 →
      (x₂ : BaseField g) = algebraMap (BaseRing g) (BaseField g) (chiCombinationForm M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def GoodLevel (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ ModularFinite g M ∧ ModularTranscendence g M ∧
  ModularGraded g M ∧ ModularRational g M ∧ TransversalRadical g M ∧
    ∀ P : ThetaPresentation g M, ∃ σ₀ n₂, IsPair P σ₀ n₂

variable (G : ℕ → ℕ)

end AbcNumberFields.ThetaHeights.ThetaConeExplicit

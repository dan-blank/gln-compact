module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Combination
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.ConjugateBiconeZero
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Twist.Bijective
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Conjugation.CyclotomicField
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Twist.Transversal
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.ThetaFunctions.CongruenceTransformation
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Bicone.FourierDescent
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Conjugation.CyclotomicBiconeTwist
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Bicone.FourierExpansion
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Fourier.SiegelUniqueness
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Bicone.TwistFourierCoefficients
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Bicone.BihomogeneousComponents
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Fourier.MonomialFrequencyFinite
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Fourier.MonomialThetaExpansion
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.ThetaFunctions.FourierSeriesUnique
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Fourier.MonomialLattice
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Conjugation.KernelSpanSubfield
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Fourier.MonomialTwist
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Bicone.TwistComponents
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Topology
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.WittVector.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.DedekindDomain.Different
public import AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.Defs
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaQuasiPeriodic
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.SiegelActionPreservesSpace
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Main
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.ThetaFunctionTransformation
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.Main
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.CongruenceSubgroup.LevelTwoElementaryMatrices
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.NowhereZeroQuasiPeriodic
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionDifferentiable
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.SiegelFixedFiniteOrder
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.MinkowskiFiniteOrderLemma
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.SiegelActionProduct
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.SiegelActionIdentity
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.InjectiveEven
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.StabilizerOrbits

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix MvPolynomial Complex

def ThetaFactorQuadraticTwo : Prop :=
  ∀ (g : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), Siegel τ → Siegel τ' →
    (∀ z, ThetaProportional 2 τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        thetaFunctionVector 2 τ' (R *ᵥ z + b) =
          Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • thetaFunctionVector 2 τ z

def ThetaFactorQuadraticTwoOf : Prop :=
  ThetaFunctionDifferentiable → ThetaVectorNonzeroEven → ThetaMapInjectiveTwo →
    ThetaQuasiPeriodic → NowhereZeroExpQuadratic → ThetaFactorQuadraticTwo

def AffineTorusMapSymplecticTwo : Prop :=
  ∀ (g M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 0 < M → 2 ∣ M → Siegel τ → Siegel τ' →
    (∀ z, ThetaProportional 2 τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ torsionPoint τ M p q + b = torsionPoint τ' M p q + ((2 : ℕ) : ℂ) • latticePoint τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      CongruentOne (M * 2) γ ∧ τ' = siegelAction γ τ

def AffineTorusMapSymplecticTwoOf : Prop :=
  ThetaQuasiPeriodic → ThetaVectorNonzeroEven → ThetaFactorQuadraticTwo →
    AffineTorusMapSymplecticTwo

def NullClassNonzeroTwo : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g M), 0 < M → 2 ∣ M →
    Siegel τ → ∃ c', SameClass M 2 c c' ∧ thetaConstant M τ c' ≠ 0

def NullClassNonzeroTwoOf : Prop :=
  ThetaVectorNonzeroEven → NullClassNonzeroTwo

def NullMapCongruentTwo : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ → Siegel τ' → NullProportional M τ τ' →
      ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
        CongruentOne (M * 2) γ ∧ τ' = siegelAction γ τ

end AbcNumberFields.ThetaHeights

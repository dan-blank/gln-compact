module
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

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial AbcNumberFields.Preliminaries₃ AbcNumberFields.Projective TensorProduct

variable {g M : ℕ}

namespace ThetaCone

variable (T : ThetaCone g M)

structure IsFamily (N : ℕ) (F : GradedFamily T.cone.coordRing (TotalField g) g) where
  openEquiv : F.Open ≃ Fin T.r
  den_eq : ∀ i, F.den i = T.denominator N (openEquiv i)
  covectorEquiv : F.Covector ≃ Characteristic g M
  minor_eq : ∀ E, F.minor E = T.cone.classOf (T.D (covectorEquiv ∘ E))
  frameEquiv : F.Frame ≃ {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
  jacobian_eq : ∀ f, F.jacobian f = T.cone.classOf (T.cone.W (frameEquiv f))
  member : F.Frame → F.Member → T.cone.θ
  frame_eq : ∀ f i, F.frame f i = T.cone.classOf (X (.inl (member f i)))
  scale_form : ∀ (d : ℕ) (G : BaseRing g), IsFormOfDegree d G → F.scale (baseElement g G) = 2 ^ d * baseElement g G
  bad_pos : 0 < F.bad
  covectorDegree_eq : F.covectorDegree = 1
  volumeDegree_eq : F.volumeDegree = 2
  jacobianDegree_eq : F.jacobianDegree = frameDegree g

end ThetaCone

end AbcNumberFields.ThetaHeights

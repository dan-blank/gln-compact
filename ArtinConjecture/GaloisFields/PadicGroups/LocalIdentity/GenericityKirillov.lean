import ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.MackeyCoefficient
import ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.Steps
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def GelfandKazhdanSupercuspidalGeneric : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n), 1 ≤ n → σ.SC → σ.Generic
def DeepAsm2 : Prop := LocalCorrespondence.LocalDataNonempty → EllipticIsCompactInduction → CliffordInducingTypeDimensionBound → DeepMatrixCoefficient → DeepFormalDegreeBound → DeepDataC

def WhittakerNonvanishingLargeWeightGap : Prop := ∀ N : ℕ, 0 < N → ∃ κ₀ : ℕ, ∀ (l : Fin N → ℤ) (κ : ℕ) (v Φ : Matrix (Fin N) (Fin N) ℂ → ℂ),
  κ₀ ≤ κ → 1 ≤ κ → (∀ i j : Fin N, i < j → (κ : ℤ) ≤ l j - l i) → IsInPrincipalSeries l v →
  IsUnitaryGroupFinite v → ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {g | IsUnit g.det} → (∀ g, ‖g.det‖ = 1 → v g = ArtinGalois.KA.vec l g) →
  ∀ μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ), IsProbabilityMeasure μ → μ.IsMulRightInvariant → PhiOf μ v Φ →
  ∀ ψ : AddChar ℂ Circle, Continuous ψ → ψ ≠ 1 → (∀ x : ℝ, ψ (x : ℂ) = 1) →
    ∃ a : Matrix (Fin N) (Fin N) ℂ, IsUnit a.det ∧ WPhiInf ψ (fun s => Φ (a⁻¹ * s * a.map conj)) ≠ 0
def L2asm2 : Prop := OrthogonalPeriodWellDefined → WhittakerNonvanishingLargeWeightGap → OrthogonalPeriodDerivativeDecay → PrincipalSeriesTestVectorExists → ArchimedeanTestFunctionWeak
end ArtinGalois.EllipticWhittakerLocal

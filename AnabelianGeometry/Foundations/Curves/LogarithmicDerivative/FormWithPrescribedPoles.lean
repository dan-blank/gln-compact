import Mathlib
import AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Rationality

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def PdW : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (E₁ : IntermediateField K Ω) (X Y' : C.Dv), k0 K k Ω ≤ E₁ →
    X ∈ RationallySpannedDivisors C E₁ → X ∈ B.DegreeZeroDivisors Ω C.F →
    ∀ ga : C.F, ga ≠ 0 → B.IsDivOf Ω C.F ga (p • Y' - X) →
      ∃ w₀ ∈ C.FunctionSubfieldOver E₁, Δ.dl ga - w₀ ∈ Δ.FormsWithBoundedPoles 0

def ResidueMemFieldOfDefinition : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (E₁ : IntermediateField K Ω), k0 K k Ω ≤ E₁ →
    ∀ ξ : C.CurvePlace₂ →₀ C.F, IsRationalRepartition k C ξ → ∀ w ∈ C.FunctionSubfieldOver E₁, Δ.pr ξ w ∈ E₁

def ResiduePairingAdditiveInForm : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
    ∀ (ξ : C.CurvePlace₂ →₀ C.F) (w w' : C.F), Δ.pr ξ (w - w') = Δ.pr ξ w - Δ.pr ξ w'

def BaseConstantsLeField : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C' : Cv K Ω, ∀ P : C'.CurvePlace₂,
  ∀ (E₁ : IntermediateField K Ω),
    (E₁ = C'.ptF (k0 K k Ω) P ∨ ∀ a : Ω, a ∈ E₁ ↔ ∃ b ∈ C'.ptF (k0 K k Ω) P, a = b ^ p) →
    k0 K k Ω ≤ E₁

end PadicSections.G.Mv

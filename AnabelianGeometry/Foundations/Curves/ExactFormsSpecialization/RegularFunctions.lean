import Mathlib
import AnabelianGeometry.Foundations.Curves.ExactForms.CoefficientMatrix

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def LocalRadicalMembership : Prop :=
  ∀ (Ω : Type) [Field Ω] (R : Subring Ω) (e : R →+* Ω) (g : ℕ) (x y : Fin g → R),
    (∀ 𝔭 : Ideal R, 𝔭.IsPrime → 𝔭 ≤ RingHom.ker e → (∀ i, y i ∈ 𝔭) → ∀ i, x i ∈ 𝔭) →
    ∃ (s : R) (M : ℕ) (b : Fin g → Fin g → R), e s ≠ 0 ∧ 1 ≤ M ∧
      ∀ i, s * x i ^ M = ∑ r, b i r * y r

def PrimeIsKernelOfMapToField : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (L₀ : Subfield Ω) (R : Subring Ω),
    (∀ c ∈ L₀, c ∈ R) → (∀ n : ℕ, ∃ z : Fin n → Ω, AlgebraicIndependent L₀ z) →
    (∃ (n : ℕ) (t : Fin n → Ω), ∀ a ∈ R,
      IsAlgebraic (Subfield.closure ((L₀ : Set Ω) ∪ Set.range t)) a) →
    ∀ 𝔭 : Ideal R, 𝔭.IsPrime → ∃ (τ : R →+* Ω) (L' : Subfield Ω), IsAlgClosed L' ∧
      (∀ a, τ a ∈ L') ∧ RingHom.ker τ = 𝔭 ∧ ∀ (c : R), (c : Ω) ∈ L₀ → τ c = c

def ValueRingFiniteTrdeg : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P →
    ∃ (n : ℕ) (t : Fin n → Ω), ∀ a ∈ GenericValueRing C (k0 K k Ω) p Q P,
      IsAlgebraic (Subfield.closure (((k0 K k Ω).toSubfield : Set Ω) ∪ Set.range t)) a

def TensorTaylorMap : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ τ, IsLocalParameterFamily C (k0 K k Ω) Q τ →
    ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P → ∀ sp₀, SpecializesValues C (k0 K k Ω) p Q P sp₀ → ∀ M : ℕ,
      ∃ ψ : GenericValueRing C (k0 K k Ω) p Q P →+* MvPolynomial (Fin C.g) Ω ⧸
          Ideal.span (Set.range fun j : Fin C.g => (MvPolynomial.X j : MvPolynomial (Fin C.g) Ω) ^ (M + 1)),
        (∀ i (h : LocalParameterValues τ P i ∈ GenericValueRing C (k0 K k Ω) p Q P),
          ψ ⟨_, h⟩ = Ideal.Quotient.mk _ (MvPolynomial.X i)) ∧
        ∀ r : GenericValueRing C (k0 K k Ω) p Q P, ∃ q : MvPolynomial (Fin C.g) Ω,
          ψ r = Ideal.Quotient.mk _ q ∧ sp₀.SpecializesTo₂ r (MvPolynomial.constantCoeff q)

end PadicSections.G

import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part10

noncomputable section

open Classical

namespace PadicSections.G.PBasisExpansionStatement

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def P : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ (x : S.X) (y : Ω), y ∈ S.E (k0 K k Ω) x →
    ∃ a : ℕ → ℕ → Ω, (∀ i j, a i j ∈ S.E (k0 K k Ω) x) ∧
      y = ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, a i j ^ p * S.t₁ ^ i * S.t₂ ^ j

def U : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ (x : S.X) (a b : ℕ → ℕ → Ω), (∀ i j, a i j ∈ S.E (k0 K k Ω) x) →
    (∀ i j, b i j ∈ S.E (k0 K k Ω) x) →
    ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, a i j ^ p * S.t₁ ^ i * S.t₂ ^ j =
      ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, b i j ^ p * S.t₁ ^ i * S.t₂ ^ j →
    ∀ i j, i < p → j < p → a i j = b i j

def Q : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ (σ : Ω ≃ₐ[K] Ω) (x x' : S.X), (∀ c ∈ S.E₀ (k0 K k Ω), σ c = c) →
    x'.1 = ZarhinThetaJacobians.cl T (σ • S.rep x) → ∀ c ∈ S.E (k0 K k Ω) x, σ c ∈ S.E (k0 K k Ω) x'

def R : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → S.t₁ ∈ S.E₀ (k0 K k Ω) ∧ S.t₂ ∈ S.E₀ (k0 K k Ω)

end PadicSections.G.PBasisExpansionStatement

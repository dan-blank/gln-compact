import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.DegreeBoundStatements

noncomputable section

open Classical

namespace PadicSections.G.GaloisStatements

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.SingleLevelData PadicSections.G.DegreeBoundStatements

def FiniteIndexMovesByLattice : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (e : ℕ) (C : Finset T.M), (∃ n : ℕ, ¬ p ∣ n ∧ ∀ c ∈ C, c ∈ T.TorsionPreimageSubgroup n ∧ T.IsFixedOverSubfield (k0 K k Ω) c) →
    ∀ (N : ℕ) (b : Fin N → T.M), Reps k T (e ^ 2) b →
    ∃ V : Subgroup (Ω ≃ₐ[K] Ω), V.index ≠ 0 ∧ ∀ σ ∈ V,
      (∀ c ∈ C, σ • c - c ∈ T.Λ) ∧ ∀ j, σ • b j - b j ∈ T.Λ

end PadicSections.G.GaloisStatements

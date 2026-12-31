import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.Defs

noncomputable section

open Classical

namespace PadicSections.G.DegreeDimensionBounds

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree

def SectionValueSpan (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (T : ThetaVarietyData K Ω) (N : ℕ) (Y : T.M) : Submodule (k0 K k Ω) Ω :=
  Submodule.span (k0 K k Ω) {a | ∃ f ∈ T.Sec (k0 K k Ω) N 0, a = f Y}

def MultiplicationDegreeLowerBound : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ X : T.M, T.Gen h (k0 K k Ω) X → ∀ j N : ℕ, 2 ≤ j → ¬ p ∣ j → j ^ 2 + 2 ≤ N →
    j ^ (2 * h) ≤ Module.finrank (k0 K k Ω) (SectionValueSpan K k Ω T N X)

def DegreeUpperBound : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (Y : T.M) (N : ℕ), 2 ≤ N → Module.finrank (k0 K k Ω) (SectionValueSpan K k Ω T N Y) ≤ N ^ h

end PadicSections.G.DegreeDimensionBounds

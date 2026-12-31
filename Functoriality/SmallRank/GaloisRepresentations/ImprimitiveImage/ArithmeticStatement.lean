import Mathlib

namespace ImprimitiveImage

open NumberField

universe u

def IsFrobeniusAboveRationalPrime (Ω : Type u) [Field Ω] [NumberField Ω] (σ : Ω ≃ₐ[ℚ] Ω) (p : ℕ) : Prop :=
  ∃ P : Ideal (𝓞 Ω), P.IsPrime ∧ (p : 𝓞 Ω) ∈ P ∧ ∀ x : 𝓞 Ω, σ • x - x ^ p ∈ P

def ExistsSplitPrimeNotOneMod : Prop :=
  ∀ (Ω : Type u) [Field Ω] [NumberField Ω] [IsGalois ℚ Ω] (K : IntermediateField ℚ Ω)
    [IsGalois ℚ K] (d : ℕ) (δ ζ : Ω), d.Prime → 3 < d → ¬ (d : ℤ) ∣ discr K →
    δ ^ 2 = -(d : Ω) → IsPrimitiveRoot ζ d →
    ∃ σ : Ω ≃ₐ[ℚ] Ω, (∀ x ∈ K, σ x = x) ∧ σ δ = δ ∧
      ∀ p : ℕ, p.Prime → p ≠ d → IsFrobeniusAboveRationalPrime Ω σ p → ¬ p ≡ 1 [MOD d]

def ExistsPrimeConjugationFrobenius : Prop :=
  ∀ (Ω : Type u) [Field Ω] [NumberField Ω] [IsGalois ℚ Ω] (K : IntermediateField ℚ Ω)
    [IsGalois ℚ K] [IsTotallyReal K] (d n : ℕ) (δ ζ : Ω), d.Prime → ¬ (d : ℤ) ∣ discr K →
    δ ^ 2 = -(d : Ω) → 0 < n → ¬ d ∣ n → IsPrimitiveRoot ζ n →
    ∃ σ : Ω ≃ₐ[ℚ] Ω, (∀ x ∈ K, σ x = x) ∧ σ δ = δ ∧ σ ζ = ζ⁻¹ ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ n → IsFrobeniusAboveRationalPrime Ω σ p → n ∣ p + 1

def SplitPrimesNonPowerResidue : Prop :=
  ∀ (Ω : Type u) [Field Ω] [NumberField Ω] [IsGalois ℚ Ω] (m s p d : ℕ) (δ ζ α : Ω),
    m.Prime → m ≠ 2 → 1 ≤ s → p.Prime → δ ^ 2 = -(d : Ω) → IsPrimitiveRoot ζ (m ^ s) →
    α ^ m = (p : Ω) →
    ∃ σ : Ω ≃ₐ[ℚ] Ω, σ δ = δ ∧ σ ζ = ζ ∧
      ∀ t : ℕ, t.Prime → t ≠ m → t ≠ p → IsFrobeniusAboveRationalPrime Ω σ t →
        t ≡ 1 [MOD m ^ s] ∧ ¬ ∃ x : ZMod t, x ^ m = (p : ZMod t)

def ResidueCardOrderValuation : Prop :=
  ∀ (G Γ : Type u) [Group G] [Group Γ] [Finite Γ] (m t p f : ℕ) (ν : G →* Γ)
    (ε : G →* (ZMod t)ˣ) (g₀ : G), m.Prime → t.Prime → 1 ≤ f →
    t ≡ 1 [MOD m ^ (padicValNat m (Nat.card Γ) + 1 + padicValNat m f)] →
    (¬ ∃ x : ZMod t, x ^ m = (p : ZMod t)) →
    ((ε g₀ : ZMod t) = (p : ZMod t) ^ f ∨ (ε g₀⁻¹ : ZMod t) = (p : ZMod t) ^ f) →
    ∃ c o' : ℕ, orderOf ((p : ZMod t) ^ f) = m ^ c * o' ∧ ¬ m ∣ o' ∧
      padicValNat m (Nat.card Γ) + 1 ≤ c ∧
      ν (g₀ ^ (Nat.card Γ * o' * m ^ (c - 1 - padicValNat m (Nat.card Γ)))) = 1 ∧
      orderOf (ε (g₀ ^ (Nat.card Γ * o' * m ^ (c - 1 - padicValNat m (Nat.card Γ))))) = m

def ReductionInducedFromUnramified : Prop :=
  ∀ (k V : Type u) [Field k] [AddCommGroup V] [Module k V] (m : ℕ) (β z : k)
    (A : Module.End k V), 1 ≤ m → Module.finrank k V = m → β ≠ 0 → orderOf z = m →
    (∀ j : ℕ, A.HasEigenvalue (β * z ^ j)) →
    ∃ (w : V) (v : Module.Basis (Fin m) k V), (∀ i, v i = (A ^ i.val) w) ∧
      A ^ m = algebraMap k _ (β ^ m)

end ImprimitiveImage

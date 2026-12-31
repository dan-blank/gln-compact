import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PerfectValuedField
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.TwistedFrobeniusOperator

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ)

def IsBoundedMultiplier (f m θ : ℕ) (c : ℤ) (b : WittFractionField p P) : Prop := 1 ≤ m ∧ 1 ≤ θ ∧ m * (θ + 1) < f ∧ 0 ≤ c ∧
  dg p b 0 = 1 ∧ b ∈ RadiusValuationAtLeast p ι 1 0 ∧ b ∈ GG p ι θ 0 c

def EventuallyNear (s : ℕ → WittFractionField p P) (x : WittFractionField p P) (N : ℤ) (D : ℚ) : Prop :=
  ∀ᶠ I in Filter.atTop, s I - x ∈ DeepDigitsBelow p ι N D

def IsNullSequence₂ (s : ℕ → WittFractionField p P) : Prop := ∀ N D, EventuallyNear p ι s 0 N D

def IsEigenSequence (f m : ℕ) (b : WittFractionField p P) (ρ h : ℚ) (s : ℕ → WittFractionField p P) : Prop :=
  (∀ I, s I ∈ RadiusValuationAtLeast p ι ρ (h * ρ)) ∧ IsNullSequence₂ p ι (fun I => TwistedFrobeniusOperator p f m b (s I) - s I) ∧
  ∀ N D, ∃ x, EventuallyNear p ι s x N D

def HasFiniteLevelUpTo (θ C : ℕ) (s : ℕ → WittFractionField p P) (N : ℕ) : Prop :=
  ∃ σ ∈ GG p ι θ (-((C * Nat.log 2 (N + 2) : ℕ) : ℤ)) (C : ℤ),
    EventuallyNear p ι s σ (N : ℤ) (((C : ℚ) + 1) * ((N : ℚ) + 1))

def Z1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f m θ : ℕ) (c : ℤ) (b : WittFractionField p P) (r₀ k N μ : ℤ) (D : ℚ) (x σ : WittFractionField p P),
    IsBoundedMultiplier p ι f m θ c b → x ∈ WittDigitsVanishBelow p (-μ) → -μ ≤ r₀ → 0 ≤ D →
    (((N + μ : ℤ) : ℚ)) ≤ ((p : ℚ) ^ f - 1) * D → σ ∈ GG p ι θ r₀ k → x - σ ∈ DeepDigitsBelow p ι N D →
    TwistedFrobeniusOperator p f m b x - x ∈ DeepDigitsBelow p ι N D →
    ∃ σ' ∈ GG p ι θ r₀ (max (k - (f : ℤ)) c + (m : ℤ) * (θ : ℤ)), x - σ' ∈ DeepDigitsBelow p ι (N - (m : ℤ)) D)

def Z2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f m θ : ℕ) (c : ℤ) (b : WittFractionField p P) (ρ : ℚ) (s : ℕ → WittFractionField p P),
    IsBoundedMultiplier p ι f m θ c b → 1 < ρ → IsEigenSequence p ι f m b ρ 0 s →
    ∃ s' : ℕ → WittFractionField p P, IsNullSequence₂ p ι (s - s') ∧ IsEigenSequence p ι f m b ρ 0 s' ∧
      ∀ I : ℕ, s' I ∈ WittDigitsVanishBelow p (-((m * I : ℕ) : ℤ)) ∧
        s' (I + 1) - s' I ∈ RadiusValuationAtLeast p ι 0 (ρ * (p : ℚ) ^ (f * I)))

def FiniteLevelEigenSequenceProperty (f m θ : ℕ) (b : WittFractionField p P) (ρ : ℚ) (a : ℕ → WittFractionField p P) : Prop :=
  ∀ (s : ℕ → WittFractionField p P) (C : ℕ), IsEigenSequence p ι f m b ρ 0 s → (∀ N, HasFiniteLevelUpTo p ι θ C s N) →
    ∃ c₀ : WittFractionField p P, (⇑(fb p))^[f] c₀ = c₀ ∧ IsNullSequence₂ p ι fun I => s I - c₀ * a I

def U1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f m θ : ℕ) (c : ℤ) (b : WittFractionField p P) (ρ : ℚ) (a : ℕ → WittFractionField p P) (C : ℕ),
    IsBoundedMultiplier p ι f m θ c b → 1 < ρ → FiniteLevelEigenSequenceProperty p ι f m θ b ρ a → IsEigenSequence p ι f m b ρ 0 a →
    ∃ N₀ : ℕ, ∀ s : ℕ → WittFractionField p P, IsEigenSequence p ι f m b ρ 0 s → (∀ N ≤ N₀, HasFiniteLevelUpTo p ι θ C s N) →
      ∃ (c₀ : WittFractionField p P) (s' : ℕ → WittFractionField p P), (⇑(fb p))^[f] c₀ = c₀ ∧ IsEigenSequence p ι f m b ρ 1 s' ∧
        IsNullSequence₂ p ι fun I => s I - c₀ * a I - s' I)

def PP : Set (WittFractionField p P) :=
  {x | x ∈ WittDigitsVanishBelow p 0 ∧ ∃ c : ℚ, ∀ r : ℕ, ((-c * (p : ℚ) ^ r : ℚ) : WithTop ℚ) ≤ vv ι (dg p x (r : ℤ))}

end Loc
end G
end PadicSections

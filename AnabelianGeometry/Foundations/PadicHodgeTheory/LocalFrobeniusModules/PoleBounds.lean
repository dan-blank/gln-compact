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

def Z1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f m θ : ℕ) (c : ℤ) (b : WittFractionField p P) (r₀ k N μ : ℤ) (D : ℚ) (x σ : WittFractionField p P),
    IsBoundedMultiplier p ι f m θ c b → x ∈ WittDigitsVanishBelow p (-μ) → -μ ≤ r₀ → 0 ≤ D →
    (((N + μ : ℤ) : ℚ)) ≤ ((p : ℚ) ^ f - 1) * D → σ ∈ GG p ι θ r₀ k → x - σ ∈ DeepDigitsBelow p ι N D →
    TwistedFrobeniusOperator p f m b x - x ∈ DeepDigitsBelow p ι N D →
    ∃ σ' ∈ GG p ι θ r₀ (max (k - (f : ℤ)) c + (m : ℤ) * (θ : ℤ)), x - σ' ∈ DeepDigitsBelow p ι (N - (m : ℤ)) D)

end Loc
end G
end PadicSections

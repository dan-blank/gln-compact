import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.BilateralSums
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PoleBounds

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) (ρ₀ : ℚ) (R : ValuedFrobeniusRingDatum p P)

def H3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (s : R.B) (n : ℤ) (e ρ₁ : ℚ), (∀ ρ > ρ₁, ((n * ρ + e : ℚ) : WithTop ℚ) ≤ R.v ρ s) →
    ∃ x ∈ B0 p ι ρ₀ ∩ WittDigitsVanishBelow p n, s = R.j x)

def D5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ C : ℚ) (f : ℕ) (b : WittFractionField p P), 1 ≤ f → 0 < C → 100 * C ≤ ρ₀ → IsUnitWithoutZerosBeyondRadius p ι ρ₀ b →
    ∃ u, IsUnitWithoutZerosBeyondRadius p ι ρ₀ u ∧ Bd p ι ρ₀ C (b * (⇑(fb p))^[f] u / u))

end Loc
end G
end PadicSections

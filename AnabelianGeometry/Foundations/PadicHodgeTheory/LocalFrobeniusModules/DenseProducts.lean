import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.SingleWord
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.TensorSquares

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P)

def Cv : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (ρ₁ ρ ρ₂ h : ℚ) (s : R.B), ρ₀ < ρ₁ → ρ₁ ≤ ρ → ρ ≤ ρ₂ → HasHeightAtRadius p R ρ₁ h s →
    HasHeightAtRadius p R ρ₂ h s → HasHeightAtRadius p R ρ h s))

end Loc
end G
end PadicSections

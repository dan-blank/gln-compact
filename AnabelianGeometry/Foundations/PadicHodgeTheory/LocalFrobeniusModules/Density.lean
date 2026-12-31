import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.CyclicTuples
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.Multipliers

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) (ρ₀ : ℚ) (f : ℕ) [NeZero f] (R : ValuedFrobeniusRingDatum p P) (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P))

def Og (w : ℕ) (G : CyclicWittTuple p f P) (s : R.B) : Prop :=
  ∃ σ, Orb p ι ρ₀ f R (w * f) (b2 p f β ^ w) (g0 p f β w G) σ s

end Loc
end G
end PadicSections

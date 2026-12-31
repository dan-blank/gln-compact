import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.Multipliers
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.Convergence
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.HeightsAndLattices
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ConstantDescent
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ApproximateEigenvector
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.FrobeniusCoinvariants

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P)

def HasHeightAtRadius (ρ h : ℚ) (s : R.B) : Prop := ValuationGeHeightMulRadius (R.v ρ) ρ h s

end Loc
end G
end PadicSections

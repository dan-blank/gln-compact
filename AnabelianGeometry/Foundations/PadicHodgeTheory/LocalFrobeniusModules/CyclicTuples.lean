import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PerfectValuedField
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.TwistedFrobeniusOperator

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ)

abbrev CyclicWittTuple (f : ℕ) (P : Type) [Field P] : Type := ZMod f → WittFractionField p P

variable (f : ℕ) [NeZero f] (β : CyclicWittTuple p f P)

structure CyclicFrameData where
  C : ℕ
  B : CyclicWittTuple p f P
  η : ZMod f → P
  e : P → Fin 4 → CyclicWittTuple p f P
  cl : P → WittFractionField p P

variable (Y : CyclicFrameData p f (P := P))

end Loc
end G
end PadicSections

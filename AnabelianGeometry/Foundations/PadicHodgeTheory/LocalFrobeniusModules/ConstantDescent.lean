import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PoleBounds

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ)

abbrev M2 (P : Type) [Field P] : Type := Matrix (Fin 2) (Fin 2) (WittFractionField p P)

end Loc
end G
end PadicSections

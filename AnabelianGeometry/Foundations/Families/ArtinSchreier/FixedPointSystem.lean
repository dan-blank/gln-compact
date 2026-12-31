import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open Matrix

abbrev ShiftScaleGroup (p : ℕ) (F : Type) [Field F] : Type := Multiplicative (ZMod p) × Fˣ

end G
end PadicSections

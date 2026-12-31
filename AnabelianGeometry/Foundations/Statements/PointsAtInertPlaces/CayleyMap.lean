import Mathlib
import AnabelianGeometry.Foundations.NumberFields.JacobiSums.Valuations

noncomputable section

namespace PadicSections
namespace G
namespace BrumerPadicLogarithms

open Classical Filter NumberField

def Γ {L : Type} [Field L] (t : L) : L := (1 + t) / (1 - t)

end BrumerPadicLogarithms
end G
end PadicSections

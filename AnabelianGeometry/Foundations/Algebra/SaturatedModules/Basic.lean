import AnabelianGeometry.Foundations.Curves.FunctionFieldData.Defs
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial

variable (X : FrobeniusLevelData)

theorem ker_reduction_of_isFrobeniusLevelData (hX : X.IsFrobeniusLevelData) : RingHom.ker X.red = X.pA := by
  obtain ⟨hk1, hmax, hnil, hfin, hchar, hpr, hF1, hyu, hsiW, hsiy, hsifr, hredW, hker, hfd, hgal, hff, hmon, hD0u, hrange, hact, hhist, hpl⟩ := hX
  exact hker

end FrobeniusLevelData
end Hzk
end G
end PadicSections

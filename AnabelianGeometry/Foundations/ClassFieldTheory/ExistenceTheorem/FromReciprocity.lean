import Mathlib
import AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.Density

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem cFInjL_holds : ChebotarevGaloisCharacterUnique := cFInjL_of cFDenL_holds

theorem cFTame_holds_of (hId : BId) (hRD : GaloisCharacterReciprocity) (hB : TameCharacterCount) (hD : TameExistenceDescent) : TameClassFieldExistence :=
  tameClassFieldExistence_of_count_descent (artinReciprocityCharacters_of_reciprocity hId hRD) cFInjL_holds hB hD

end FunctionFieldLFunctionRoots
end G
end PadicSections

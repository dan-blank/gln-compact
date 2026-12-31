import Mathlib
import AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.SeparableStatements
import AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.FromHeckePullback
import AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacters.Count
import AnabelianGeometry.Foundations.ClassFieldTheory.CharacterExtension.Main

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem artinSchreierCountModConst_holds_of (hId : BId) (hRD : GaloisCharacterReciprocity) : ArtinSchreierCountModConst :=
  artinSchreierCountModConst_of (artinReciprocityCharacters_of_reciprocity hId hRD)

end FunctionFieldLFunctionRoots
end G
end PadicSections

import Mathlib
import AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.GeometricFieldData
import AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.ClassGroup

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem p1_holds_of (hTL3 : AbelianisedLayerKummer.SingleFunctionFieldTorsion) (hZt : StableRankEqUnitRootCount) (hW : HR.WeilSchmidtFrobenius) (hS : ConstantExtensionFrobeniusData) : ArtinSchreierClassesFiniteTorsion :=
  cFP1L2_of hTL3 hZt p1V_holds hW hS

end FunctionFieldLFunctionRoots
end G
end PadicSections

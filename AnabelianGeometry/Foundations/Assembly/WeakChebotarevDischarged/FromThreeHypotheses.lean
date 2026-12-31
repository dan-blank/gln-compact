import AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Main
import AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Main
import AnabelianGeometry.Foundations.Assembly.ReconstructionThirdStep.Main
import AnabelianGeometry.Foundations.Curves.LogarithmicForms.Main
import AnabelianGeometry.Foundations.Assembly.FunctionFieldHomomorphisms.Global
import AnabelianGeometry.Foundations.Assembly.FunctionFieldHomomorphisms.Part02
import AnabelianGeometry.Foundations.Curves.Chebotarev.Main

namespace PadicSections
namespace G

theorem e0_of_open (hM : BlockM) (hT : BlockT) (hL : BlockL) : E0 :=
  e0_of_all_blocks blockK_holds blockC_holds blockH_holds hM hT hL global_block_holds kummerDatum_block_holds

end G
end PadicSections

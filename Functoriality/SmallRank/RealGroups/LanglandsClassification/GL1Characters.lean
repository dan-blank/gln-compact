import Functoriality.SmallRank.Statements.AutomorphicRepresentations.ClassificationAndLFunctions
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.BadulescuRenardClassification
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL.Loc
variable {𝕜 : Type} [RCLike 𝕜]
variable {M : Submodule ℂ (GL (Fin 1) 𝕜 → ℂ)}
theorem ext1 {a b : GL (Fin 1) 𝕜} (h : a.val 0 0 = b.val 0 0) : a = b := Units.ext (by
  ext i j; rwa [Subsingleton.elim i 0, Subsingleton.elim j 0])
end AutomorphicRepresentationsGL.BadulescuRenardClassification

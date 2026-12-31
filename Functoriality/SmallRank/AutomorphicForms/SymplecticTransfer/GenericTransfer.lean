import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.BlockEmbeddings
import Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.Statement
import Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.WhittakerHeredity
open NumberField Matrix Function
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer Lt Lc SymmetricPowerDeduction.Loc WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
variable {x : Pt} {n : ℕ}
def tot (D : SymplecticLeviDatum x.v n) (r : ℤ → ℝ) : Par x := ∑ c ∈ positiveWeightValues D.lam, shift (r c) (rec' x _ (D.δ c))
variable (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems)
include W P
end AutomorphicRepresentationsGL.Sp

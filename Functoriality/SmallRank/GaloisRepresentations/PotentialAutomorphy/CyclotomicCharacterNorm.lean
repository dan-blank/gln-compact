import Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.LB
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime]
theorem continuousLocalEmbedding_restrict_injective (x : Pt) : Function.Injective fun τ : ContinuousLocalEmbedding x l => τ.1.comp (algebraMap x.k x.K) := fun τ τ' h =>
  Subtype.ext (RingHom.ext (dense_ext τ.2 τ'.2 fun a => DFunLike.congr_fun h a))
instance (x : Pt) : Finite (ContinuousLocalEmbedding x l) := .of_injective _ (continuousLocalEmbedding_restrict_injective x)
end AutomorphicRepresentationsGL.LB

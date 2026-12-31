import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.Statement
import Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.TeichmullerLift
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ResidualTwist
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ConjugationTransport
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.CrystallineInertia
section
open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.H.a
section
variable {A : Type} [CommRing A]

lemma tw_val (r : Rep 2 A) (θ : G → Aˣ) (g : G) : (TensorProductLifting.tw r θ g).val = (θ g : A) • (r g).val := by
  ext i j
  simp [TensorProductLifting.tw, TensorProductLifting.dg, Matrix.diagonal_mul]

end

end TotallyRealModularity.H.a
end
end

import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open PolarisedDeformation (eta)
open EllipticTateModule (IsOpenKernelHom)
open TotallyRealModularity.SerreNebentypus (IsTeichmullerCharacter eQ)
open TotallyRealModularity.G (IsResiduallyAutomorphicOverCM LargeResidualData HasLargeImage₂ ResidualPotentialAutomorphy LgK entriesInPrimeField IsAttachedToParallelWeightForm ek)
noncomputable section
namespace TotallyRealModularity.H
variable {l : ℕ} [Fact l.Prime]
structure PotCrystallineAnyRamificationRep (F : Fld) (R : Rep 2 (Ol l)) : Prop where
  rep : IsRep (Gal F) R
  ae : AutomorphyLifting.UnrAe F R
  pcr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P R ∧ PadicHodge.D.dR 2 l F P R (eta l 2)
end TotallyRealModularity.H

import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.RationalPolarisation
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.FiniteOrderCharacters
import Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.HarrisTrick
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ChoiceOfFields
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.Hypotheses
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.IntertwiningFormSchur
open PolarisedDeformation DworkFamily

variable {n p : ℕ} [Fact p.Prime]

local instance : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl

end DworkFamily.FontaineMazurAllRanks.IntertwiningFormSchur
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.IntertwiningFormSchur
open PolarisedDeformation DworkFamily DworkFamily.F

variable {n p : ℕ} [Fact p.Prime]

local instance : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl

end DworkFamily.FontaineMazurAllRanks.IntertwiningFormSchur

end
end

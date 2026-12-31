import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Defs
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X
open PolarisedDeformation DworkFamily DworkFamily.F

structure IsAutomorphicOfWeight (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l))
    (μ : HodgeTateWeightFamily l) (π : Cusp K (Fin n)) : Prop where
  conjSelfDual₂ : IsUnitaryConjSelfDual π
  ra : π.IsRegularAlgebraic
  inf : InfMu ι μ π
  att : IsAttachedIntegerExponent π ι (hf n) r

end DworkFamily.X
end
end

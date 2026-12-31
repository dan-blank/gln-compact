import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.RankBound
import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.TwistedBlocks
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts Sum
variable {B Δ ι : Type} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] [CommGroup Δ] [Fintype Δ] [DecidableEq Δ]
  {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {v : ι → Place p} {c : ι → ι}

structure CoefficientDatum (p : ℕ) where
  L : LimitField p
  ι : Type
  [f : Fintype ι]
  [d : DecidableEq ι]
  w : ι → Place p
  e : Bool
  J : Finset ι

attribute [local instance] CoefficientDatum.f CoefficientDatum.d

end ArtinSoluble.G.LayerInduction

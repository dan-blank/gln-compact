import ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.Bound
namespace ArtinSoluble.G
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {v : Place p} {W Z F : Set (Place p)}
variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
namespace Ctx
theorem Ample.inC (h : C.Ample L) (hL : IsLayer D L) (hw : Lines D L w c) (sp : ∀ i, (w i).Split D.K L) (hχ : C.Passes L χ w) :
    InC (rk D L) (C.A L χ w).uncurry := 
  TwistRankBound.inC_of_spec (TwistRankBound.inC_of_passes h hL hw sp hχ) (Gauge.spec_inj C.inc_injective (C.A L χ w).uncurry)
end Ctx
end ArtinSoluble.G

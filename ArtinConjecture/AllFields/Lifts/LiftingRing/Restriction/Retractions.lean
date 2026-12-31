import ArtinConjecture.AllFields.Lifts.LiftingRing.SetDefs
import ArtinConjecture.AllFields.Lifts.LiftingRing.CarryCocycle
import ArtinConjecture.AllFields.GaloisPoints.DeepPrimeGenerators
import ArtinConjecture.AllFields.Lifts.Twists.TameSymbol
import ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.LiftRestriction
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {b : Base F} {b' : Base F'} {S T : F.Lev} {S' T' : F'.Lev} {A R R' : Type} [CommRing A] [CommRing R] [CommRing R']
open BaseChange₃.UnitsAndCharacters DiscreteCohomology EnlargementTwists.Aux
open EnlargementTwists
variable {v w : F.Prime} {g h : F.G}

theorem tors_lc (t : g ∈ Tors v) : IsOfFinOrder ((chosenPlaceAbove₃ v).lc g) := (tor_iff (chosenPlaceAbove₃ v) t.1).1 t.2
end ArtinAllFields.GaloisLifts.LiftingRing.LiftRestriction

import ArtinConjecture.AllFields.Lifts.Twists.Defs
import ArtinConjecture.AllFields.Monodromy.AmpleMonotone
noncomputable section
namespace ArtinAllFields.GaloisLifts.EnlargementTwists
open ArtinSoluble Fld BaseChange₃.UnitsAndCharacters Function
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F L : Fld E} {m : ℕ} {Γ : Subgroup (𝔾 p)} {S T T' : F.Lev} {w : Place p}

open Aux

theorem Adds.refl : Adds Γ S S := ⟨.refl _, fun _ a b => (b a).elim⟩
end ArtinAllFields.GaloisLifts.EnlargementTwists

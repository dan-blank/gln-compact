import ArtinConjecture.AllFields.GammaSpaces.LadderLimits.FilteredModuleDefs
import ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.TruncatedHomology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim
open Tr

variable {A W R ι : Type} [CommRing A] {Y : Set A} {y : List A} {E N : ModuleCat.{0} A}

variable [CommRing W] [CommRing R] [Algebra W A] (φ : W →+* R)

variable (A) in
def Semi {E : Type} [AddCommGroup E] [Module A E] (ℓ : E →+ R) : Prop := ∀ w v, ℓ (algebraMap W A w • v) = φ w * ℓ v

variable {φ} {π : W} {j : ℕ} {𝔞 : Ideal A}

variable [IsDomain W] [IsPrincipalIdealRing W]

end ArtinAllFields.GammaSpaceModel.Lim

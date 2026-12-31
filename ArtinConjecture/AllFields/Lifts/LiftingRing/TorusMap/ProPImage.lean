import ArtinConjecture.AllFields.Lifts.LiftingRing.Representability
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.Tor
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Base F} {S₀ S T : F.Lev} {A R R' k k' : Type} [CommRing A] [CommRing R] [CommRing R'] [Field k] [Field k']
variable (f : 𝒴 n b S →+* R) {v : F.Prime} {g h : F.G}

def rep : F.G →* Ot (pt f).t := letI := f.toAlgebra; ⟨⟨fun g => Ot.of _ ((pt f).x g).y, congrArg El.y (isLift_pt f).one⟩, (isLift_pt f).mul_y⟩
def mat : F.G →* Mat n R := (Ot.mat _).toMonoidHom.comp (rep f)
theorem mat_apply (g) : mat f g = (pt f).mat g := rfl
theorem mat_comp (j : R →+* R') (g) : (pt (j.comp f)).mat g = ((pt f).mat g).map j := (map_toMat (pt f).t j _).symm

variable {w : Place p} (t : w ∉ pPlaces p)
include t

end ArtinAllFields.GaloisLifts.LiftingRing.Tor

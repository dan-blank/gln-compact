import ArtinConjecture.AllFields.Lifts.LiftingRing.LocalLifts.DecompositionGroup
import ArtinConjecture.AllFields.Lifts.LiftingRing.LocalLifts.ProPSubgroup
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
open ArtinSoluble ArtinSoluble.CA Gal Topology IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Base F} {S : F.Lev} {v w : F.Prime} {A R R' : Type} [CommRing A] [CommRing R] [CommRing R']

variable [Algebra A R] {π : R →+* R'} {f : 𝒴 n b S →+* R'} {t : Fin n → R} {κ : F.Prime → El n R}

variable (A π f t κ) in
structure IsThickeningDatum : Prop where
  range : f.range ≤ (π.comp (algebraMap A R)).range
  ht : π ∘ t = (pt f).t
  hκ : ∀ w ∈ b.null, (κ w).y = 1 ∧ (κ w).map π = kappa (pt f).t (pt f).x w

end ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts

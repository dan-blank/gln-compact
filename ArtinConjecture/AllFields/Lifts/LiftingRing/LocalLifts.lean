import ArtinConjecture.AllFields.Lifts.LiftingRing.LocalLifts.LocalHomomorphisms
import ArtinConjecture.AllFields.GaloisPoints.FreePoints
import ArtinConjecture.SolubleLayers.Algebra.Determinants.NewtonIdentities
import ArtinConjecture.AllFields.Lifts.LiftingRing.Representability
import ArtinConjecture.AllFields.Lifts.LiftingRing.Duality.FiniteQuotientLimit
import ArtinConjecture.AllFields.Lifts.LiftingRing.Smoothness.ContinuousSections
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Base F} {S₀ S T : F.Lev} {A R R' k k' : Type} [CommRing A] [CommRing R] [CommRing R'] [Field k] [Field k']

variable (A) in
structure Thick [Algebra A R] (π : R →+* R') (f : 𝒴 n b S →+* R') (t : Fin n → R) (κ : F.Prime → El n R) : Prop where
  surj : Surjective π
  nil : IsNilpotent (p : R)
  range : f.range ≤ (π.comp (algebraMap A R)).range
  t : π ∘ t = (pt f).t
  κ : ∀ w ∈ b.null, (κ w).y = 1 ∧ (κ w).map π = kappa (pt f).t (pt f).x w

end ArtinAllFields.GaloisLifts.LiftingRing

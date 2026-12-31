import ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.IdealDefs
import ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
import ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.AugmentedRing
open IsLocalRing Ideal ArtinAllFields ArtinAllFields.CyclicPatchedModules

variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] {f : A →+* B} [IsLocalHom f]
variable {J : Ideal A} {x y : A}

theorem colon_map (fl : f.Flat) {I : Ideal A} (h : ∀ z, x * z ∈ J → z ∈ I) {z : B} (hz : f x * z ∈ J.map f) :
    z ∈ I.map f := by
  letI := f.toAlgebra
  haveI : Module.Flat A B := fl
  exact ArtinSoluble.FlatColon.mem h hz

end ArtinAllFieldsProofs.AugmentedRing

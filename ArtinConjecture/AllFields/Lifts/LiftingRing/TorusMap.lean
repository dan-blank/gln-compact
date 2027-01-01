import ArtinConjecture.AllFields.Lifts.LiftingRing.LocalLifts.DecompositionGroup
import ArtinConjecture.AllFields.Lifts.LiftingRing.LocalLifts.ProPSubgroup
import ArtinConjecture.AllFields.GaloisPoints.FreePoints
import ArtinConjecture.SolubleLayers.Algebra.Determinants.NewtonIdentities
import ArtinConjecture.AllFields.Selmer.Obstruction.Main
import ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.Cohomology
import ArtinConjecture.AllFields.GaloisPoints.DualCocycles.TopologicalGenerators
import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
import ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Comultiplication
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.Plucker
import ArtinConjecture.AllFields.Lifts.LiftingRing.TorusMap.LocalCharacters
import ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Base F} {S₀ S T : F.Lev} {A R R' k k' : Type} [CommRing A] [CommRing R] [CommRing R'] [Field k] [Field k']
variable {O : Type} [CommRing O] [PComplete p O] {f : 𝒴 n b S →+* R} {x x' : Pt O (T.Tor (n + 1)) R} {z : 𝒴 n b S →+* k}

instance isCNL_liftingRing_quotient_ker [Nontrivial R] : IsCNL (𝒴 n b S ⧸ RingHom.ker f) := 
  have := Ideal.Quotient.nontrivial_iff.2 (RingHom.ker_ne_top f)
  isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
instance pComplete_closure [Nontrivial R] : PComplete p (𝒴 n b S ⧸ RingHom.ker f) := 
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := RingHom.ker f))
  .of_mem (maximalIdeal _) ((isLocLift_universalLift n b S).map (Ideal.Quotient.mk (RingHom.ker f))).2

end ArtinAllFields.GaloisLifts.LiftingRing

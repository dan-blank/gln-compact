import ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
import Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import ArtinConjecture.GaloisFields.AutomorphicForms.Weights.CuspidalOrIsobaric
import Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.WeightConventionPairing
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} {D : Datum B}


theorem same {E : CharactersWithLocalConditions.Fld} [NumberField E] {n : ℕ} (hn : 0 < n) (π π' : AutomorphicRepresentationsGL.Cusp E (Fin n))
    (h : ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat (π.loc v) = AutomorphicTensorProduct.sat (π'.loc v)) : π = π' := by
  have := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds CyclicBaseChange.Top.inn E {AutomorphicTensorProduct.cf π hn} {AutomorphicTensorProduct.cf π' hn} (h.mono fun v hv => by simpa [AutomorphicTensorProduct.satI] using hv)
  have e := Multiset.singleton_inj.1 this
  have e' := congrArg Subtype.val e
  exact eq_of_heq (Sigma.mk.inj e').2

end ArtinGaloisProofs.WeightConventionPairing

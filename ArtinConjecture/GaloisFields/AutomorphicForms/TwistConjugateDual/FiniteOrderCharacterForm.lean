import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
import Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Topology Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8B_tw
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)

variable {K : Fld} [NumberField K] {η : Gal K →* ℂˣ}

theorem det_cont {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {n : ℕ} :
    Continuous fun g : GL (Fin n) A => GeneralLinearGroup.det g :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_det, by
    refine (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) A)).matrix_det.congr fun g => ?_
    rw [← map_inv]; rfl⟩

end ArtinGaloisProofs.F8B_tw

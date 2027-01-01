import ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.LocalCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix Topology
noncomputable section
namespace ArtinGaloisProofs.F8B_hk2
open ArtinGalois.Fam.F8B_hk2 ArtinGalois.Aut
open LocalCorrespondence (lf)
variable {K : Type} [Field K] [NumberField K]

@[simp] theorem uFh_apply (v : RamanujanSelberg.Pl K) (x : (v.adicCompletion K)ˣ) : localIdeleHom v x = uF v x := rfl

end ArtinGaloisProofs.F8B_hk2

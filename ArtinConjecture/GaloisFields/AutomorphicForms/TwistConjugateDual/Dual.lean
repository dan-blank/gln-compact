import ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.Twist
import ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.DualParameters

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Topology Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8B_tw
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)
open LocalCorrespondence (lf)
open ArtinGalois.Fam (IsContragredientForm IsAlmostSphericalCuspForm Lies HasEmbeddingParameter)

variable {K : Fld} [NumberField K] {n : ℕ} {φ φ' : RamanujanSelberg.G K n → ℂ}

def dualIrr {w : RamanujanSelberg.Pl K} (σ : LocalCorrespondence.Irr (lf w) n) : LocalCorrespondence.Irr (lf w) n where
  V := σ.V
  π := σ.π.comp th
  smooth a := (σ.smooth a).preimage SymplecticTransfer.starGL_cont
  irr := by
    haveI := σ.irr
    refine (OrderIso.isSimpleOrder_iff (β := Subrepresentation σ.π)
      { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by simpa [th_th] using S.apply_mem_toSubmodule (th g) hv⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.apply_mem_toSubmodule (th g) hv⟩
        left_inv := fun S => rfl
        right_inv := fun S => rfl
        map_rel_iff' := Iff.rfl }).2 inferInstance

end ArtinGaloisProofs.F8B_tw

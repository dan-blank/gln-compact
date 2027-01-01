import ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.ConjugateParameters
import ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.Twist

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Topology Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8B_tw
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)
open LocalCorrespondence (lf)
open ArtinGalois.Fam (IsGaloisConjugateForm IsAlmostSphericalCuspForm Lies)
open AutomorphicRepresentationsGL (plE completionTransportEquiv)

variable {K : Fld} [NumberField K] {n : ℕ} {φ φ' : RamanujanSelberg.G K n → ℂ} {g : AbsGaloisRat} {s : K ≃+* K}

theorem symm_cont (σ : K ≃+* K) (w : RamanujanSelberg.Pl K) : Continuous (completionTransportEquiv σ w).symm :=
  NonSolubleDescent.LocalEmbeddingCasts.continuous_localEquiv_symm σ w

def conjCompletionExt (σ : K ≃+* K) (w : RamanujanSelberg.Pl K) : LocalCorrespondence.Ext (lf w) (lf (plE σ w)) where
  f := (completionTransportEquiv σ w).symm.toRingHom
  cont := symm_cont σ w
  b := IsAlgClosure.equivOfEquiv (lf w).Kb (lf (plE σ w)).Kb (completionTransportEquiv σ w).symm
  comm a := IsAlgClosure.equivOfEquiv_algebraMap _ _ (completionTransportEquiv σ w).symm a

def conjIrr (σ : K ≃+* K) {w : RamanujanSelberg.Pl K} (π : LocalCorrespondence.Irr (lf w) n) : LocalCorrespondence.Irr (lf (plE σ w)) n where
  V := π.V
  π := π.π.comp (lT σ w)
  smooth a := (π.smooth a).preimage (AutomorphicRepresentationsGL.glmap_cont (f := (completionTransportEquiv σ w).toRingHom) (AutomorphicRepresentationsGL.continuous_completionTransportEquiv w))
  irr := by
    haveI := π.irr
    refine (OrderIso.isSimpleOrder_iff (β := Subrepresentation π.π)
      { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by
          have e : π.π (lT σ w (localTransportInv σ w g)) v = π.π g v := congrArg (fun k => π.π k v) (localTransport_localTransportInv σ w g)
          exact e ▸ S.apply_mem_toSubmodule (localTransportInv σ w g) hv⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.apply_mem_toSubmodule (lT σ w g) hv⟩
        left_inv := fun S => rfl
        right_inv := fun S => rfl
        map_rel_iff' := Iff.rfl }).2 inferInstance

end ArtinGaloisProofs.F8B_tw

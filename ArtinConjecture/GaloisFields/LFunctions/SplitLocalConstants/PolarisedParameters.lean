import ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.WeilDeligneDuality
import ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.UnramifiedTwist
import ArtinConjecture.GaloisFields.Statements.AutomorphicForms.FormsAndMeasures
import ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.DualParameters
import ArtinConjecture.GaloisFields.AutomorphicForms.TransposeInverse.HarishChandraDual
import ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.ConjugateParameters
import ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
import ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.Uniqueness
import ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.Dual
import ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
import Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems

open scoped Classical
open NumberField IsDedekindDomain ArtinGalois.AutZ
open Filter (cofinite)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality
open ArtinGaloisProofs.F8B_tw (mv th lT localTransportInv localTransport_localTransportInv cjM good_conjugateMap good_dualForm th_jFin conjugateMap_localEmbedding th_th)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def transposeInverseTwist {w : RamanujanSelberg.Pl K} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n where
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

theorem transposeInverseTwist_isDual {w : RamanujanSelberg.Pl K} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) : (transposeInverseTwist σ).IsDual σ := by
  refine ArtinGaloisProofs.GelfandKazhdanDual₂.isDual_of_transposeInverse_twist _ _ _ _ ?_
  let P : (LocalCorrespondence.lf w).G n := ArtinGaloisProofs.GelfandKazhdanDual₂.reversalMatrix₄ n (LocalCorrespondence.lf w).K
  let Q : σ.V ≃ₗ[ℂ] σ.V :=
    LinearEquiv.ofLinearMap (σ.π P) (σ.π P⁻¹)
      (LinearMap.ext fun v => by simp [← Module.End.mul_apply, ← map_mul])
      (LinearMap.ext fun v => by simp [← Module.End.mul_apply, ← map_mul])
  refine ⟨Q, fun g v => ?_⟩
  show σ.π P (σ.π g v) = σ.π (th (ArtinGalois.Fam.inverseTransposeHom₄ g)) (σ.π P v)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  refine congrArg (fun k => σ.π k v) ?_
  have e := ArtinGaloisProofs.GelfandKazhdanDual₂.star_eq (ArtinGalois.Fam.inverseTransposeHom₄ g)
  have e2 : ArtinGalois.Fam.inverseTransposeHom₄ (ArtinGalois.Fam.inverseTransposeHom₄ g) = g := Units.ext (Matrix.ext fun i j => by
    simp [ArtinGalois.Fam.inverseTransposeHom₄, ← Matrix.transpose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit)])
  rw [ArtinGaloisProofs.F8B_tw.th_apply, e, e2, inv_mul_cancel_right]

def cjI (c : K ≃+* K) {w : RamanujanSelberg.Pl K} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) : LocalCorrespondence.Irr (LocalCorrespondence.lf (AutomorphicRepresentationsGL.plE c w)) n where
  V := σ.V
  π := σ.π.comp (lT c w)
  smooth a := (σ.smooth a).preimage (AutomorphicRepresentationsGL.glmap_cont (f := (AutomorphicRepresentationsGL.completionTransportEquiv c w).toRingHom) (AutomorphicRepresentationsGL.continuous_completionTransportEquiv w))
  irr := by
    haveI := σ.irr
    refine (OrderIso.isSimpleOrder_iff (β := Subrepresentation σ.π)
      { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by
          have e : σ.π (lT c w (localTransportInv c w g)) v = σ.π g v := congrArg (fun k => σ.π k v) (localTransport_localTransportInv c w g)
          exact e ▸ S.apply_mem_toSubmodule (localTransportInv c w g) hv⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.apply_mem_toSubmodule (lT c w g) hv⟩
        left_inv := fun S => rfl
        right_inv := fun S => rfl
        map_rel_iff' := Iff.rfl }).2 inferInstance

end ArtinGaloisProofs.SplitTateLocalConstantDuality

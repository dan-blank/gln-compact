import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part01

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.UniformisationDescent

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U IsogenyEstimate.V.VeluTranslates

noncomputable section

section CM

variable (l : ℂ) (L : PeriodPair) (hf : shiftedWeierstrassCubic L (a2 l) = f l) (β : ℂ)

def phiFun (P : (Leg l).toAffine.Point) : (Leg l).toAffine.Point :=
  weierstrassParametrisation L (a2 l) (Leg l) (β * ((u2_leg l L hf).2.2 P).choose)

theorem phiFun_psi (hβL : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    phiFun l L hf β (weierstrassParametrisation L (a2 l) (Leg l) z) = weierstrassParametrisation L (a2 l) (Leg l) (β * z) := by
  obtain ⟨hadd, hker, hsurj⟩ := u2_leg l L hf
  have hc := (hsurj (weierstrassParametrisation L (a2 l) (Leg l) z)).choose_spec
  unfold phiFun
  rw [psi_eq_of_sub_mem l L hadd hker] at hc ⊢
  rw [← mul_sub]
  exact hβL _ hc

def phi (hβL : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (Leg l).toAffine.Point →+ (Leg l).toAffine.Point :=
  AddMonoidHom.mk' (phiFun l L hf β) (by
    intro P Q
    obtain ⟨hadd, hker, hsurj⟩ := u2_leg l L hf
    obtain ⟨p, rfl⟩ := hsurj P
    obtain ⟨q, rfl⟩ := hsurj Q
    rw [← hadd, phiFun_psi l L hf β hβL, phiFun_psi l L hf β hβL, phiFun_psi l L hf β hβL, mul_add,
      hadd])

end CM

end

end IsogenyEstimate.TranscendenceArgument.UniformisationDescent

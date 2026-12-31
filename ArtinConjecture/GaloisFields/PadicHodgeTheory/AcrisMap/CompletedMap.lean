import ArtinConjecture.GaloisFields.PadicHodgeTheory.AcrisMap.DividedPowerMap
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
namespace ArtinGaloisProofs.beta178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def toAdicCompletionRingHom {R : Type} [CommRing R] (I : Ideal R) : R →+* AdicCompletion I R := algebraMap R (AdicCompletion I R)

section G
variable (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O]

theorem ιQ_eq (o : O) : ιQ p O o = toAdicCompletionRingHom (Ideal.span {AnnulusTensorVariable p O}) (o ⊗ₜ 1) := by
  rw [ιQ, RingHom.comp_apply, iRC, compMap_of, baseChangeInclusion_apply_eq_tmul_one]; rfl

theorem annulusBaseChangeAction_of (g : Γ p) (y : AnnulusTensor p O) :
    annulusBaseChangeAction p O g (toAdicCompletionRingHom (Ideal.span {AnnulusTensorVariable p O}) y) = toAdicCompletionRingHom (Ideal.span {AnnulusTensorVariable p O}) (annulusTensorAction p O g y) := by
  rw [annulusBaseChangeAction]; exact compMap_of _ _ _ _ y

end G

end
end ArtinGaloisProofs.beta178

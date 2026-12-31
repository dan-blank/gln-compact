import ArtinConjecture.GaloisFields.Families.DatumGalois.FrobeniusSign
set_option autoImplicit false
open scoped Classical Pointwise
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum Ground CycExt Kf sqrtF TotReal)
noncomputable section
namespace ArtinGaloisProofs.F0K_gal

variable {B : ArtinGalois.Fam.Base} {d1 : I1} {d2 : I2 d1} {d3 : I3 B.p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} {d11 : ReflectionTowerDatum d10}

theorem omega_inf_sup_eq_F {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) : d10.Ω ⊓ (D.K ⊔ (D.F ⊔ d6.Mt)) = D.F := by
  have hFD := ArtinGaloisProofs.F0K_psi.F_le_and_le_omega hD
  have := ArtinGaloisProofs.F0K_psi.finiteDimensional_K_sup_Mt (d6 := d6) d9
  refine le_antisymm (fun x hx => ?_) (le_inf hFD.2 (le_sup_of_le_right le_sup_left))
  have hx1 : x ∈ d10.Ω := (inf_le_left : d10.Ω ⊓ (D.K ⊔ (D.F ⊔ d6.Mt)) ≤ d10.Ω) hx
  have hx2 : x ∈ D.K ⊔ (D.F ⊔ d6.Mt) := (inf_le_right : d10.Ω ⊓ (D.K ⊔ (D.F ⊔ d6.Mt)) ≤ _) hx
  refine ArtinGaloisProofs.b1_omega.mem_of_fix fun g hg => ?_
  obtain ⟨h, hh, e⟩ := ArtinGaloisProofs.b1_omega.surj d10.hΩ.1 (ArtinGaloisProofs.F0K_psi.stable_K_sup_Mt d9) d10.hΩ.2.2.2.2.1 g
    (RegularReciprocity.PadicHodgeComparison.gal_anti hFD.1 hg)
  have hb : h⁻¹ * g ∈ Gal (D.K ⊔ (D.F ⊔ d6.Mt)) := by
    refine RegularReciprocity.PadicHodgeComparison.gal_anti (big_le hD) (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨?_, ?_⟩)
    · exact RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun y hy => by rw [AlgEquiv.mul_apply, e y hy, ArtinGaloisProofs.F0K_psi.inv_app]
    · exact mul_mem (inv_mem (RegularReciprocity.PadicHodgeComparison.gal_anti hFD.2 hh)) hg
  have e1 : (h⁻¹ * g) x = x := RegularReciprocity.PadicHodgeComparison.mem_gal.1 hb x hx2
  rw [ArtinGaloisProofs.F0K_psi.app_of_inv h g x e1]
  exact RegularReciprocity.PadicHodgeComparison.mem_gal.1 hh x hx1

end ArtinGaloisProofs.F0K_gal

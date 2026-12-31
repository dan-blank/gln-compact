import ArtinConjecture.GaloisFields.Families.DatumGalois.Splitting
set_option autoImplicit false
open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum Ground CycExt Kf sqrtF TotReal)
noncomputable section
namespace ArtinGaloisProofs.F0K_gal

theorem max_smul {P : Ideal Zb} (hP : P.IsMaximal) (g : AbsGaloisRat) : (g • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_equiv _

theorem nat_mem {X : Fld} {P Q : Ideal Zb} (h : LieOverSamePlace X P Q) (n : ℕ) (hn : (n : Zb) ∈ P) : (n : Zb) ∈ Q := by
  have h1 : (n : 𝓞 X) ∈ P.under (𝓞 X) := by
    change algebraMap (𝓞 X) Zb (n : 𝓞 X) ∈ P
    rwa [map_natCast]
  rw [show P.under (𝓞 X) = Q.under (𝓞 X) from h] at h1
  change algebraMap (𝓞 X) Zb (n : 𝓞 X) ∈ Q at h1
  rwa [map_natCast] at h1

variable {B : ArtinGalois.Fam.Base} {d1 : I1} {d2 : I2 d1} {d3 : I3 B.p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} {d11 : ReflectionTowerDatum d10}

theorem field_le_overfield_smallPlace : d6.M ≤ d6.Mt := fun x hx => ArtinGaloisProofs.b1_omega.mem_of_fix fun h hh => by
  obtain ⟨a, b, -⟩ := (d6.hMt h).1 hh
  exact RegularReciprocity.PadicHodgeComparison.mem_gal.1 ((d6.hM h).2 ⟨a, b⟩) x hx

theorem p_mem {D : ArtinGalois.Fam.Datum B} {P : Ideal Zb} (hP : ArtinGalois.Fam.Lies P D.vv) : (B.p : Zb) ∈ P := by
  have h : (B.p : 𝓞 D.kk) ∈ P.under (𝓞 D.kk) := by rw [hP.2]; exact D.hvv
  change algebraMap (𝓞 D.kk) Zb (B.p : 𝓞 D.kk) ∈ P at h
  rwa [map_natCast] at h

end ArtinGaloisProofs.F0K_gal

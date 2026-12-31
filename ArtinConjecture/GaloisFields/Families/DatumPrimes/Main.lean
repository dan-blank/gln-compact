import ArtinConjecture.GaloisFields.Families.DatumPrimes.NormCongruence
import ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.AllLayers
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Pointwise
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob cyc qN)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum Kf LieOverSamePlace TotReal Ground)
open ArtinGalois.Fam (Base Datum Lies PlaceLiesAbove DatumOf)
noncomputable section
namespace ArtinGaloisProofs.F0K_dat

lemma transport {d1 : I1} {d2 : I2 d1} (B : Base) {d3 : I3 B.p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
    {d7 : I7 d6} (hE : B.E = d2.E) (hj : B.jp = d3.j) (F' : Fld) (v : RamanujanSelberg.Pl F') (vv : RamanujanSelberg.Pl d7.kk) :
    (∃ w : RamanujanSelberg.Pl (B.E ⊔ F' : Fld), PlaceLiesAbove w v ∧ (∃ e : RamanujanSelberg.Pl B.E, PlaceLiesAbove w e ∧ ArtinGalois.Fam.Ind (B.jp.comp (algebraMap B.E Qb)) e) ∧
      PlaceLiesAbove w vv) →
    ∃ w : RamanujanSelberg.Pl (d2.E ⊔ F' : Fld), PlaceLiesAbove w v ∧ (∃ e : RamanujanSelberg.Pl d2.E, PlaceLiesAbove w e ∧ ArtinGalois.Fam.Ind (d3.j.comp (algebraMap d2.E Qb)) e) ∧
      PlaceLiesAbove w vv := by
  obtain ⟨b, p, hp, h7, κ, hκ, iC, jp, E, dE, spl⟩ := B
  dsimp only at hE hj ⊢
  subst hE
  rintro ⟨w, h1, ⟨e, he1, he2⟩, h3⟩
  exact ⟨w, h1, ⟨e, he1, hj ▸ he2⟩, h3⟩

end ArtinGaloisProofs.F0K_dat

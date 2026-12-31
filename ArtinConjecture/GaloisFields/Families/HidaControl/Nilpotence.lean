import ArtinConjecture.GaloisFields.Families.HidaControl.CohomologyEmbedding
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

section defs
variable {B : Base} {D : Datum B} {c : Coef B}

abbrev MbR (W0 : BasicWeightData D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R)
    (cc : ℕ) : Representation R (LevelSubgroup D 0 cc) (MaW D c (DescendedBasicLattice c W0) R) :=
  twistedWeightModuleRep D c (DescendedBasicLattice c W0) R 0 cc
    (fun u => Units.map φR.toMonoidHom (Units.map f0.rangeRestrict.toMonoidHom (nebentypusInvUnit D c u)))

def basicDiagonalAction (W0 : BasicWeightData D) (R : Type) [CommRing R] [Algebra c.O R] (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) :
    MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R :=
  if h : (B.p : 𝓞 D.K) ∈ w.asIdeal then
    scAct D (DescendedBasicLattice c W0) R (lowestWeightEigenvalue (basic D) ⟨w, h⟩ π)⁻¹ (Classical.epsilon (IsUniformiserDiagonalElement ⟨w, h⟩ π)) else 0

def IsHeckeOpsQuotientModule (W0 : BasicWeightData D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (R : Type) [CommRing R] [Algebra c.O R] (φR : f0.range →+* R)
    (cc : ℕ) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)
    (ψT : PlaceOutsideLevel D 0 → Fin D.N → (FuR D (LevelSubgroup D 0 cc) (MbR W0 f0 R φR cc) ⟶ FuR D (LevelSubgroup D 0 cc) (MbR W0 f0 R φR cc)))
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D 0 cc) (MbR W0 f0 R φR cc) ⟶ FuR D (LevelSubgroup D 0 cc) (MbR W0 f0 R φR cc))) : Prop :=
  (∀ w i, ArtinGalois.Fam.IsTop D (LevelSubgroup D 0 cc) (MbR W0 f0 R φR cc) w.1 (i.val + 1) (ψT w i)) ∧
    ∀ w, IsUpOperator D (LevelSubgroup D 0 cc) (MbR W0 f0 R φR cc) w.1 (πU w) (basicDiagonalAction W0 R w.1 (πU w)) (ψU w)
end defs

end ArtinGalois.Fam

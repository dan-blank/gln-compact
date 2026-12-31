import ArtinConjecture.GaloisFields.Statements.HidaComplexes.MatrixComplexes
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}
def toLevelZeroQuotient (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) : LevelWeightDiamondAlgebra D c n →+* LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞 :=
  (Ideal.Quotient.mk 𝔞).comp ((algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0)).comp
    (MonoidAlgebra.liftNCRingHom (RingHom.id _) (1 : DiamondGroupModPow D n →* WeightIwasawaAlgebra D c) fun _ _ => Commute.one_right _))
def sn0 (n : ℕ) : LevelWeightDiamondAlgebra D c n →+* LevelWeightDiamondAlgebra D c 0 :=
  (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0)).comp
    (MonoidAlgebra.liftNCRingHom (RingHom.id _) (1 : DiamondGroupModPow D n →* WeightIwasawaAlgebra D c) fun _ _ => Commute.one_right _)
def Cx.base (C : Cx D c H) (n : ℕ) {A : Type} [CommRing A] (f : LevelWeightDiamondAlgebra D c n →+* A) : CochainComplex (ModuleCat A) ℕ :=
  toCC (C.rk n) (fun i => (C.d n i).map f) (fun i => by rw [← Matrix.map_mul, C.dd n i, Matrix.map_zero _ (map_zero f)])
def HeckeMapsToLevelZero (n : ℕ) (t : AbstractLevelHeckeAlgebra D c n) (t0 : AbstractLevelHeckeAlgebra D c 0) : Prop :=
  ∃ P : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n), AbstractLevelHeckeAlgebra.mk D c P = t ∧
    AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.eval₂Hom ((MvPolynomial.C).comp (sn0 n)) (fun x => match x with
      | Sum.inl (w, i) => if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w.1 then MvPolynomial.X (Sum.inl (⟨w.1, h⟩, i)) else 0
      | Sum.inr w => if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w.1 then MvPolynomial.X (Sum.inr ⟨w.1, h⟩) else 0) P) = t0
end ArtinGalois.Fam

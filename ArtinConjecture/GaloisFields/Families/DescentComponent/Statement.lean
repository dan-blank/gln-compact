import ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import ArtinConjecture.GaloisFields.Statements.HidaFamilies.SimplePointComponents
import ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
import ArtinConjecture.GaloisFields.Families.DescentComponent.HenselLiftStatement
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGalois.Fam.SubfieldDescentStep
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

def T2Data [CanP] {B : Base} {D2 : Datum B} {c : Coef B} (𝔊2 : Loci D2 c) (φ2 : RamanujanSelberg.G D2.K D2.N → ℂ) (T : Cmp D2 c)
    (x : T.A →+* Ql B.p) : Prop :=
  T.IsComp 𝔊2 ∧ (∃ χ, Arith.IsOrigin χ ∧ T.IsPt χ x φ2) ∧
  (∀ (T' : Cmp D2 c) (x' : T'.A →+* Ql B.p), T'.IsComp 𝔊2 → (∃ χ, Arith.IsOrigin χ ∧ T'.IsPt χ x' φ2) →
    RingHom.ker T'.π = RingHom.ker T.π) ∧
  IsLocalRing T.A ∧ Module.Finite (WeightDiamondIwasawaAlgebra D2 c) T.A ∧ Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D2 c) T.A) ∧
  (∀ (Q : Ideal T.A) [Q.IsPrime], Q = RingHom.ker x → Algebra.IsEtaleAt (WeightDiamondIwasawaAlgebra D2 c) Q) ∧
  ∀ t : T.A, (∀ (χ : Arith D2) (x' : T.A →+* Ql B.p) Fs, IsOfFinOrder χ.μ → LimOf χ (x'.comp T.π) Fs →
    (∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl D2.K, ¬ D2.LiesAbovePlaceSet₂ (D2.P ∪ D2.AuxiliaryPlaceSet₂ n) w → UnrAt w (Fs n)) → x' t = 0) → t = 0

def GamTriv : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → BaseChangeTowerProperties → HeckeBaseChangeHom → DescentsExistUnique → DescentsToralLevelZero → DescendedOldformExists → SimplePointUniqueComponent → SimplePointLimitEigensystem →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (A : F0 D) φ0, Seed A c φ0 →
  ∀ (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) (l : ℕ), l.Prime →
  ArtinGalois.Data.CycExt l K1 K2 → Sol K2 D.K →
  ∀ (φ1 : RamanujanSelberg.G K1 D.N → ℂ) (φ2 : RamanujanSelberg.G K2 D.N → ℂ), A.IsDesc K1 φ1 → A.IsDesc K2 φ2 → IsCuspidalBaseChange₃ φ1 φ2 →
  ∀ (𝔊2 : Loci (D.sub K2 (h1.trans h12) h2) c), Canon 𝔊2 → ∀ (T : Cmp (D.sub K2 (h1.trans h12) h2) c) (x : T.A →+* Ql B.p),
  T2Data 𝔊2 φ2 T x → ∀ g : AbsGaloisRat, g ∈ Gal K1 → g ∉ Gal K2 →
  (∀ t t', ActRel g t t' → T.π t' = T.π t) ∧
  ∀ (H : Type) (C : Cx (D.sub K2 (h1.trans h12) h2) c H), 𝔊2 = C.loci → C.FamilyComplexHypotheses →
  ∀ (χ : Arith (D.sub K2 (h1.trans h12) h2)) (x' : T.A →+* Ql B.p) Fs, IsOfFinOrder χ.μ →
    C.Simple (D.sub K2 (h1.trans h12) h2).β (x'.comp T.π) → LimOf χ (x'.comp T.π) Fs →
    (∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl K2, ¬ (D.sub K2 (h1.trans h12) h2).LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w → UnrAt w (Fs n)) →
    ∀ᶠ n in NatHyperfilter₂, IsGaloisConjugateForm g (Fs n) (Fs n)

end ArtinGalois.Fam.SubfieldDescentStep

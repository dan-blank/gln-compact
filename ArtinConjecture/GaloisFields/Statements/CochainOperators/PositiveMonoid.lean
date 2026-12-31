import Mathlib
import ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory
section fix
variable {B : Base} (D : Datum B)
def IsGalOpI (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) (γ : AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹)
    (φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) : Prop :=
  ∀ (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0))
    (hP : ∀ x ∈ DescendedBasicLattice c W0, P x ∈ DescendedBasicLattice c W0),
    (∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) → Continuous a → IsPermV D W0 γ hγ P →
    ∀ f g, (φ.hom.toLinearMap f).1 (gA D a γ g) =
      LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((P.restrictScalars c.O).restrict hP) (f.1 g)
def galMapI (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) (γ : AbsGaloisRat) (hγ' : GalK D γ⁻¹)
    (φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) :
    LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) :=
  groupCohomology.cochainsMap (gK D γ⁻¹ hγ') φ
def leviLowerBlockDet (w : RamanujanSelberg.Pl D.K) (k : ℕ) (x : GL (Fin D.N) (w.adicCompletion D.K)) : w.adicCompletion D.K :=
  if Str D w then lowerBlockDet D k x else lowerBlockDet D k (inverseTransposeHom₄ x)
def logUnitPartLeviLowerBlockDet (n : ℕ) (x : FiniteAdelicGL₁₁ D) : DiamondGroupModPow D n :=
  ∏ᶠ (w : RamanujanSelberg.Pl D.K) (_ : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w), if h : ∃ i : Fin D.r, PlaceLiesAbove w (D.q i n) then
    Multiplicative.ofAdd (Pi.single h.choose (Multiplicative.toAdd (D.lg h.choose n (Classical.epsilon
      fun r : (𝓞 D.F ⧸ (D.q h.choose n).asIdeal)ˣ => ∃ (e : (D.q h.choose n).adicCompletion D.F →+* w.adicCompletion D.K)
        (a : ℤ) (y : 𝓞 D.F), (∀ z : D.F, e (algebraMap D.F _ z) = baseToCompletion (D := D) w z) ∧
        Ideal.Quotient.mk _ y = (r : 𝓞 D.F ⧸ (D.q h.choose n).asIdeal) ∧
        Valued.v (leviLowerBlockDet D w (B.b + 1) (atW D w x) * (e (D.unif h.choose n)) ^ (-a) - baseToCompletion (D := D) w (y : D.F)) < 1))))
    else 1
def positiveMonoidAction (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (x : FiniteAdelicGL₁₁ D) : LatticeCoefficientModule D c W0 n 𝔞 →ₗ[LevelWeightDiamondAlgebra D c n ⧸ 𝔞] LatticeCoefficientModule D c W0 n 𝔞 :=
  (Ideal.Quotient.mk 𝔞 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D x)⁻¹) *
      LevelWeightDiamondAlgebra.of D c (logUnitPartLeviLowerBlockDet D n x)⁻¹)) • scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) 1 (pPart D x)
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
def IsPosK (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (w : RamanujanSelberg.Pl D.K) (k : ℕ) (mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M)
    (ψ : FuR D U ρ ⟶ FuR D U ρ) : Prop :=
  ∀ (n : ℕ) (j : Fin D.r), PlaceLiesAbove w (D.q j n) → ∀ (e : (D.q j n).adicCompletion D.F →+* w.adicCompletion D.K),
    (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w x) →
    ∀ t, IsLocAt D w (Matrix.diagonal fun j' : Fin D.N => if j'.val < k then
      (if Str D w then e (D.unif j n) else (e (D.unif j n))⁻¹) else 1) t → IsDoubleCosetOperator D U ρ t mact ψ
def IsPositiveDiagonalOperator (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (w : RamanujanSelberg.Pl D.K) (i : ℕ) (mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M)
    (ψ : FuR D U ρ ⟶ FuR D U ρ) : Prop := i ≤ B.b + 1 ∧ IsPosK D U ρ w i mact ψ
def IsShiftedNegativeDiagonalOperator (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (w : RamanujanSelberg.Pl D.K) (i : ℕ) (mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M)
    (ψ : FuR D U ρ ⟶ FuR D U ρ) : Prop := i ≤ B.b ∧ IsPosK D U ρ w (B.b + 1 + i) mact ψ
def IsLeviCentralOperator (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (w : RamanujanSelberg.Pl D.K) (mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M)
    (ψ : FuR D U ρ ⟶ FuR D U ρ) : Prop := IsPosK D U ρ w (B.b + 1) mact ψ
end fix
section nodes3
variable {B : Base}
def OpHyp (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) : Prop :=
  OpenId 𝔞 ∧ 1 ≤ cc ∧ TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1)
def SphericalHeckeOperatorsExist : Prop := ∀ (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ), OpHyp D c W0 n 𝔞 cc →
  ∀ w : RamanujanSelberg.Pl D.K, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w →
    (∀ i, 1 ≤ i → i ≤ D.N → ∃ ψ, IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i ψ) ∧
    ∃ ψ, IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w ψ
def UpOperatorsExist : Prop := ∀ (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ), OpHyp D c W0 n 𝔞 cc →
  ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ D.P w → ∀ π, IsUnif π → ∃ ψ, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ
def HeckeAlgebraOperatorsExist : Prop := ∀ (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ), OpHyp D c W0 n 𝔞 cc →
  ∀ hh : RamifiedHeckeFunction D c W0, ∃ ψ, IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ
def PositiveOperatorsExist : Prop := ∀ (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ), OpHyp D c W0 n 𝔞 cc →
  ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w →
    let U := LevelSubgroup D n cc; let ρ := coefficientModuleRep D c W0 n 𝔞 cc
    (∀ i ≤ B.b + 1, ∃ ψ, IsPositiveDiagonalOperator D U ρ w i (positiveMonoidAction D c W0 n 𝔞) ψ) ∧
    (∀ i ≤ B.b, ∃ ψ, IsShiftedNegativeDiagonalOperator D U ρ w i (positiveMonoidAction D c W0 n 𝔞) ψ) ∧ ∃ ψ, IsLeviCentralOperator D U ρ w (positiveMonoidAction D c W0 n 𝔞) ψ
end nodes3
end ArtinGalois.Fam

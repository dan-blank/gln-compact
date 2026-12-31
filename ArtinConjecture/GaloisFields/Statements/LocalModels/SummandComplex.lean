import ArtinConjecture.GaloisFields.Statements.LocalModels.MinimalModels
import ArtinConjecture.GaloisFields.Statements.LevelComparison.Hypotheses
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam

def OpPin : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ),
  OpHyp D c W0 n 𝔞 cc →
  (∀ (w : RamanujanSelberg.Pl D.K) (i : ℕ) (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
    ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → 1 ≤ i → i ≤ D.N →
    IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i ψ → IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i ψ' → ψ = ψ') ∧
  (∀ (w : RamanujanSelberg.Pl D.K) (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
    ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w →
    IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w ψ → IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w ψ' → ψ = ψ') ∧
  (∀ (hh : RamifiedHeckeFunction D c W0) (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
    IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ → IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ' → ψ = ψ') ∧
  (∀ (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K)
    (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)), D.LiesAbovePlaceSet₂ D.P w →
    IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ →
    IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ' → ψ = ψ') ∧
  (∀ (w : RamanujanSelberg.Pl D.K) (i : ℕ)
    (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)), D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w →
    IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i (positiveMonoidAction D c W0 n 𝔞) ψ →
    IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i (positiveMonoidAction D c W0 n 𝔞) ψ' → ψ = ψ') ∧
  (∀ (w : RamanujanSelberg.Pl D.K) (i : ℕ)
    (ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)), D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w →
    IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i (positiveMonoidAction D c W0 n 𝔞) ψ →
    IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i (positiveMonoidAction D c W0 n 𝔞) ψ' → ψ = ψ') ∧
  (∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹)
    (φ φ' : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
    IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ → IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ' → φ = φ')

end ArtinGalois.Fam

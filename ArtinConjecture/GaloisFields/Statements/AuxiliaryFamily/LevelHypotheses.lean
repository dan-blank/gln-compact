import ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.Defs
set_option autoImplicit false
open CategoryTheory Matrix ArtinGalois.Fam
namespace ArtinGalois.ZZ
def NebentypusSmallLevel : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (n j cc : ℕ), 1 ≤ cc →
  ∃ J' : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)), (∀ w, IsOpen (J' w : Set (GL (Fin D.N) (w.adicCompletion D.K)))) ∧
    ∀ u ∈ LevelSubgroup D n cc, (∀ w, D.LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w → atW D w u ∈ J' w) → inverseNebentypus D c n (aFree D c n j) u = 1
def QuotientFreeFinite : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (n j : ℕ),
  Module.Free c.O (LevelWeightDiamondAlgebra D c n ⧸ aFree D c n j) ∧ Module.Finite c.O (LevelWeightDiamondAlgebra D c n ⧸ aFree D c n j)
def NebentypusSmallAndFree : Prop := CoefficientRingProperties → WeightRingProperties → NebentypusSmallLevel ∧ QuotientFreeFinite
end ArtinGalois.ZZ

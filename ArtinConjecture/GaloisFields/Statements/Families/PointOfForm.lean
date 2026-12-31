import ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
def FormPointUnique : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ)
  (f f' : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f → EvF n χ φ f' → f = f'
end ArtinGalois.Fam

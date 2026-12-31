import ArtinConjecture.GaloisFields.Statements.HidaSlices.HidaFactors
import ArtinConjecture.GaloisFields.Statements.FamilyComplexes.Specialization
import ArtinConjecture.GaloisFields.Families.SliceRings.Statements
set_option autoImplicit false
open NumberField Filter Topology
open ArtinGalois.Fam (CanP)
namespace ArtinGalois.HidaTowerFiniteness
def DimPos : Prop := ∀ (B : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum B) (n : ℕ) (χ : ArtinGalois.Fam.Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ),
  ArtinGalois.Fam.IsForm n χ φ → ArtinGalois.Aut.Sph φ → ∃ d, 0 < d ∧ ArtinGalois.Fam.IsLevelFixedDimension φ d
def NormFin : Prop := ∀ (B : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum B) (c : ArtinGalois.Fam.Coef B),
  IsNoetherianRing (ArtinGalois.Fam.WeightIwasawaAlgebra D c) ∧ IsIntegrallyClosed (ArtinGalois.Fam.WeightIwasawaAlgebra D c)
def SMOUnr : Prop := ∀ (K : DworkFamily.St.Fld) [NumberField K] (n : ℕ) (φ φ' : RamanujanSelberg.G K n → ℂ), RamanujanSelberg.IsCuspForm φ →
  RamanujanSelberg.IsCuspForm φ' → ArtinGalois.Aut.Sph φ → ArtinGalois.Aut.Sph φ' → (∀ᶠ w in Filter.cofinite, ∀ a, RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w φ' a) →
  ∀ w a, ArtinGalois.Fam.SatAt w φ a → ArtinGalois.Fam.SatAt w φ' a
end ArtinGalois.HidaTowerFiniteness

import ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerHypotheses
set_option autoImplicit false
open NumberField Filter Topology
open ArtinGalois.Fam (CanP)
namespace ArtinGalois.StrongMultiplicityOneWeights
def SMOInf : Prop := ∀ (K : DworkFamily.St.Fld) [NumberField K] (n : ℕ) (φ φ' : RamanujanSelberg.G K n → ℂ), RamanujanSelberg.IsCuspForm φ →
  RamanujanSelberg.IsCuspForm φ' → ArtinGalois.Aut.Sph φ → ArtinGalois.Aut.Sph φ' → (∀ᶠ w in Filter.cofinite, ∀ a, RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w φ' a) →
  ∀ π π' : ArtinSoluble.Z.Form, ArtinGalois.ZW.IsOf π φ → ArtinGalois.ZW.IsOf π' φ' → ∀ g, π.wt g = π'.wt g
end ArtinGalois.StrongMultiplicityOneWeights

import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.CuspidalCohomologyInputs
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut
variable {B : Base} (D : Datum B)
def GenIn : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ) (w : RamanujanSelberg.Pl K) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n),
  RamanujanSelberg.IsCuspForm φ → Loc w φ σ → σ.Generic
end ArtinGalois.CuspidalCohomologyInputs

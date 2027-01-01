import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.HarmonicFormHypotheses
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.CuspidalCohomologyInputs
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut
variable {B : Base} (D : Datum B)
def FlathFactorisationOpenLevel : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ)
  (Uw : ∀ w : RamanujanSelberg.Pl K, Subgroup (GL (Fin n) (w.adicCompletion K))) (σw : ∀ w : RamanujanSelberg.Pl K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) n),
  RamanujanSelberg.IsCuspForm φ → Sph φ → (∀ w, Loc w φ (σw w)) → (∀ w, IsOpen (Uw w : Set (GL (Fin n) (w.adicCompletion K)))) →
  (∀ᶠ w in cofinite, Uw w = RamanujanSelberg.KO w n) →
  (∀ᶠ w in cofinite, Module.finrank ℂ (Fix (σw w) (Uw w)) = 1) ∧ ∀ w, FiniteDimensional ℂ (Fix (σw w) (Uw w))
end ArtinGalois.CuspidalCohomologyInputs

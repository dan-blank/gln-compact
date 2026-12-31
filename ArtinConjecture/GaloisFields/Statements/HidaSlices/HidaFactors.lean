import ArtinConjecture.GaloisFields.Statements.HidaSlices.HidaTowers
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (CanP)
open DworkFamily.St (Gal Ql)
open ArtinGalois.ZW (Reached IsOf IsBase IsBaseChangeFamily)
open ArtinGalois.ZV (AllSl)
open ArtinGalois.HidaLevelTowers (IsPtBC)
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HidaFactorExtension
structure HidaFac (E : Type) [CommRing E] where
  n : ℕ
  Λ : Fin (n + 1) → Type
  [cr : ∀ i, CommRing (Λ i)]
  [dom : ∀ i, IsDomain (Λ i)]
  [nor : ∀ i, IsIntegrallyClosed (Λ i)]
  q : E ≃+* ∀ i, Λ i
attribute [instance] HidaFac.cr HidaFac.dom HidaFac.nor
end ArtinGalois.HidaFactorExtension

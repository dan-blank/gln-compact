import ArtinConjecture.GaloisFields.Statements.HidaSlices.MultiplicityOneWeights
set_option autoImplicit false
open NumberField Filter Topology
open ArtinGalois.Fam (CanP)
open ArtinGalois.HidaTowerFiniteness (DimPos NormFin SMOUnr)
open ArtinGalois.StrongMultiplicityOneWeights (SMOInf)
namespace ArtinGalois.IwasawaAlgebraFiniteness
def IwasawaFiniteOverFiniteIndex : Prop := ∀ (p : ℕ) [Fact p.Prime] (A W : Type) [CommRing A] [CommGroup W] [TopologicalSpace W] [ArtinSoluble.IsFiniteZpModule p W]
  (W₀ : Subgroup W), IsClosed (W₀ : Set W) → W₀.FiniteIndex → ∀ _ : ArtinSoluble.IsFiniteZpModule p W₀,
  ((ArtinSoluble.Iwasawa.push A (⟨W₀.subtype, continuous_subtype_val⟩ : W₀ →ₜ* W)).toRingHom).Finite
end ArtinGalois.IwasawaAlgebraFiniteness

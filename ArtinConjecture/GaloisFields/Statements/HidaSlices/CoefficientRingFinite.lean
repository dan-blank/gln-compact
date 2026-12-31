import ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerImageFinite02
set_option autoImplicit false
open NumberField Filter Topology
open ArtinGalois.Fam (CanP)
open ArtinGalois.HidaTowerFiniteness (DimPos NormFin SMOUnr)
open ArtinGalois.StrongMultiplicityOneWeights (SMOInf)
namespace ArtinGalois.IntegralGeneratorsFiniteness
def CoefficientExtensionFiniteSpan : Prop := ∀ (B : ArtinGalois.Fam.Base) (c c' : ArtinGalois.Fam.Coef B), c.Ep ≤ c'.Ep → ∃ s : Finset ℂ_[B.p],
  (∀ t ∈ s, t ∈ ArtinGalois.Fam.Obr (ArtinGalois.Fam.Oof B c'.Ep)) ∧
  ∀ x ∈ ArtinGalois.Fam.Obr (ArtinGalois.Fam.Oof B c'.Ep), ∃ a : ℂ_[B.p] → ℂ_[B.p], (∀ t, a t ∈ ArtinGalois.Z.WittExtendedSubring (ArtinGalois.ZZ.CoefficientSubring c)) ∧ x = ∑ t ∈ s, a t * t
end ArtinGalois.IntegralGeneratorsFiniteness

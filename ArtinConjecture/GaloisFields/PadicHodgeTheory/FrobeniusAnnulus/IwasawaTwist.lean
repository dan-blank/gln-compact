import ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.MapToDeRham
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinGalois.AnnulusLayerDeRhamMap
open ArtinGalois.DeRhamFamilies ArtinGalois.AinfAnnulus
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def AnnulusLayerToBdRPlus : Prop :=
  7 ≤ p → ∀ (f n : ℕ) (zr : Roots p) (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O]
    (ιO : O →+* Qp p), IsLayer p O f n zr ιO → 1 ≤ n →
    (∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ o, ιO o ∈ E) →
    ∃ j : AnnulusBaseChange p O →+* BdRScalarExtension p, (∀ a, j (sA p O ((⇑(φA (p := p)))^[n] a)) = 1 ⊗ₜ ainfToBdR p a) ∧
      (∀ o, j (ιQ p O o) = ιO o ⊗ₜ 1) ∧ (∀ y, j y ∈ TensorBdRPlus p) ∧
      ∀ g y, j (annulusBaseChangeAction p O g y) = algClosureTensorMap (σD g) (j y)

end
end ArtinGalois.AnnulusLayerDeRhamMap
namespace ArtinGalois.PadicHodgeTateDualityStatements
def AnnulusLayerToBdRPlusAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AnnulusLayerDeRhamMap.AnnulusLayerToBdRPlus q
end ArtinGalois.PadicHodgeTateDualityStatements

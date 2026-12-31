import ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.Tangent
import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TrivialSubspace
import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.AllPrimes
import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.Hypotheses
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter
open scoped TensorProduct
namespace ArtinGalois.IwasawaControlTateDuality
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent ArtinGalois.TriangularDeRhamStatements

section Coch
variable {U : Type} [AddCommGroup U] [Module (Qp p) U]

def HasCoordinatesInField {d : ℕ} (E : IntermediateField ℚ_[p] (Qp p)) (bs : Module.Basis (Fin d) (Qp p) U) (v : U) : Prop :=
  ∀ i, bs.repr v i ∈ E

def RatRep {d : ℕ} (H : Subgroup (Γ p)) (E : IntermediateField ℚ_[p] (Qp p)) (bs : Module.Basis (Fin d) (Qp p) U)
    (ρ : Γ p → Module.End (Qp p) U) : Prop :=
  ∀ g ∈ H, ∀ i j, LinearMap.toMatrix bs bs (ρ g) i j ∈ E

end Coch

def TateEuler : Prop :=
  ∀ (H : Subgroup (Γ p)) (U : Type) [AddCommGroup U] [Module (Qp p) U] [FiniteDimensional (Qp p) U]
    (ρ : Γ p → Module.End (Qp p) U), IsOpen (H : Set (Γ p)) → IsRep H ρ →
    Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.H1 H ρ) = H.index * Module.finrank (Qp p) U +
      Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H ρ) + Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ))

def TateDualityNondegenerate : Prop :=
  ∀ (H : Subgroup (Γ p)) (U : Type) [AddCommGroup U] [Module (Qp p) U] [FiniteDimensional (Qp p) U]
    (ρ : Γ p → Module.End (Qp p) U), IsOpen (H : Set (Γ p)) → IsRep H ρ →
    ∀ c ∈ Z1 H ρ, (∀ c' ∈ Z1 H (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ), ArtinGalois.TateSenFontaineInputs.IsContinuousTwoCoboundary₂ H (ArtinGalois.TateSenFontaineInputs.cup ρ c c')) → c ∈ B1 H ρ

end
end ArtinGalois.IwasawaControlTateDuality

namespace ArtinGalois.PadicHodgeTateDualityStatements
def TateEulerC : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.IwasawaControlTateDuality.TateEuler q _
def TateDualityNondegenerateAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.IwasawaControlTateDuality.TateDualityNondegenerate q _
def TateEulerDualityOfParts : Prop := TateEulerC → TateDualityNondegenerateAllPrimes → TateEulerCharacteristicDualityAllPrimes
end ArtinGalois.PadicHodgeTateDualityStatements

import AnabelianGeometry.Foundations.Valuations.GaussValuation.Statements
import AnabelianGeometry.Foundations.Valuations.GaussValuation.MinpolyCoefficients
import AnabelianGeometry.Foundations.Valuations.GaussValuation.MonicRoot
import AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.UniqueExtension
noncomputable section
open Classical Polynomial
namespace PadicSections.G.NoDefectTranscendence
open PadicSections.B PadicSections.V IsLocalRing PadicSections.G.GaussPlaceIntegrality

theorem val_one_of {E : Type} [Field E] (W : ValuationSubring E) {z : E} (hz : z ≠ 0) (h1 : z ∈ W) (h2 : z⁻¹ ∈ W) :
    W.valuation z = 1 := by
  have hU : IsUnit (⟨z, h1⟩ : W) :=
    ⟨⟨⟨z, h1⟩, ⟨z⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ hz), Subtype.ext (inv_mul_cancel₀ hz)⟩, rfl⟩
  exact (W.valuation_eq_one_iff _).mp hU

end PadicSections.G.NoDefectTranscendence

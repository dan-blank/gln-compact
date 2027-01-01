import Mathlib
import AnabelianGeometry.Foundations.Curves.Chebotarev.Defs
import AnabelianGeometry.Foundations.Curves.ChebotarevDegree.FibreBound
import AnabelianGeometry.Foundations.Curves.ChebotarevDegree.FixedResidues
import AnabelianGeometry.Foundations.Curves.ChebotarevDegree.SmallDegreePoints

noncomputable section
namespace PadicSections
namespace G
namespace TwistedFrobeniusFixedPlaces
open PadicSections.B PadicSections.G.FunctionFieldChebotarev

variable {ka E E₁ : Type} [Field ka] [Finite ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁]
  {σ : E₁ ≃ₐ[E] E₁}

def fE (T : ConstantExtensionTwist ka E E₁ σ) : E →+* T.L := (algebraMap E₁ T.L).comp (algebraMap E E₁)

theorem inv_lt {k L : Type} [Field k] [Field L] [Algebra k L] (V : HPlace k L) {x : L} (hx : x ∉ V.1) :
    V.1.valuation x⁻¹ < 1 := by
  have h1 : 1 < V.1.valuation x := by rw [← not_le, V.1.valuation_le_one_iff]; exact hx
  rw [map_inv₀, inv_lt_one₀ (lt_trans zero_lt_one h1)]; exact h1

end TwistedFrobeniusFixedPlaces
end G
end PadicSections

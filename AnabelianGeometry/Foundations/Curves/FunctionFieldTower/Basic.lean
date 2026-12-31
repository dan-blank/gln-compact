import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelation
import AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

section Gen
variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F]

def tDiv : HDiv k F →+ ValuationDivisor₂ F := Finsupp.mapDomain.addMonoidHom (fun W : HPlace k F => W.1)

structure AlgClosedFunctionFieldProperties : Prop where
  deg_one : ∀ W : HPlace k F, W.deg = 1
  ord : ∀ (W : HPlace k F) (f : F) (m : ℤ), f ≠ 0 →
    (HasOrderAtValuationSubring W.1 f m ↔ ∀ t : F, IsUnif W t → W.1.valuation f = W.1.valuation t ^ m)
  isPrincipalIff : ∀ D : HDiv k F, IsPrincipalValuationDivisor₂ (tDiv k D) ↔ D ∈ Prin k F
  surj : ∀ D : ValuationDivisor₂ F, D ⊤ = 0 → ∃ E : HDiv k F, tDiv k E = D
  deg : ∀ D : HDiv k F, valuationSubringDivisorDegree (tDiv k D) = D.deg

end Gen

end G
end PadicSections

end

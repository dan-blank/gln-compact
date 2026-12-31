import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelation
import AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem tGen_deg_one : ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k →
    IsFunField k F → (∀ (V : ValuationSubring F) (c : k), algebraMap k F c ∈ V) →
    ∀ W : HPlace k F, W.deg = 1 := by
  intro k F _ _ _ hk hF _ W
  have := hk
  exact (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1 W

end G
end PadicSections

end

import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.CompatibleRoots
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable {k' : Type} [Field k'] [IsAlgClosed k']

theorem towerBase_ratFunc (l : ℕ) (hl : l.Prime) (hl0 : (l : k') ≠ 0) :
    twBase k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l :=
  ⟨inferInstance, ratFunc_isFunField k', inferInstance, inferInstance, hl, hl0⟩

theorem eq_one_of_le_one_of_mul_eq_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x y : Γ} (hx : x ≤ 1)
    (hy : y ≤ 1) (h : x * y = 1) : x = 1 := by
  refine le_antisymm hx (le_of_not_gt fun hlt => ?_)
  have : x * y ≤ x * 1 := mul_le_mul' (le_refl x) hy
  rw [h, mul_one] at this
  exact absurd hlt (not_lt.2 this)

end HR
end G
end PadicSections

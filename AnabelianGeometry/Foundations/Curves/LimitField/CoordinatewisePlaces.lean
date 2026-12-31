import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.Ultralimit.EventualGenusHypotheses
import AnabelianGeometry.Foundations.Curves.UltraproductPlaces.Membership
import AnabelianGeometry.Foundations.Curves.UltraproductPicard.PrincipalLift
import AnabelianGeometry.Foundations.Curves.UltraproductPicard.Main
import AnabelianGeometry.Foundations.Curves.UltraproductPicard.RiemannRochHypothesis
import AnabelianGeometry.Foundations.Curves.PicardTorsion.TorsionBound
import AnabelianGeometry.Foundations.Families.DefinableFunctions.FunctionDegree
import AnabelianGeometry.Foundations.Curves.FunctionDegree.EffectiveDivisors
import AnabelianGeometry.Foundations.Curves.LimitField.IsomorphismTransport
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteZeros
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel
namespace UltraproductLimitPlaces

open B UltralimitFunctionField

theorem vlt_iff {F : Type} [Field F] (V : ValuationSubring F) (x : F) :
    V.valuation x < 1 ↔ x ∈ V ∧ (x ≠ 0 → x⁻¹ ∉ V) := by
  by_cases hx : x = 0
  · simp [hx]
  have hp : 0 < V.valuation x := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx
  constructor
  · intro h
    refine ⟨(V.valuation_le_one_iff x).1 h.le, fun _ hinv => ?_⟩
    have h2 := (V.valuation_le_one_iff _).2 hinv
    rw [map_inv₀] at h2
    exact absurd h (not_lt.2 ((inv_le_one₀ hp).1 h2))
  · rintro ⟨h1, h2⟩
    refine lt_of_le_of_ne ((V.valuation_le_one_iff x).2 h1) (fun heq => h2 hx ?_)
    rw [← V.valuation_le_one_iff, map_inv₀, heq, inv_one]

variable {U : Ultrafilter ℕ} {k N : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (N i)]
  [∀ i, Algebra (k i) (N i)] {S : IntermediateField (UP U k) (UP U N)}
  {pl : (∀ i, HPlace (k i) (N i)) → HPlace (UP U k) S}

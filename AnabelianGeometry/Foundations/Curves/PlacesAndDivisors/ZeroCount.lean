import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G
namespace PowerDifferenceZeroBound

open B UltralimitFunctionField

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem pole_sum_le (hF : IsFunField k F) {Y : F} (hY : Y ≠ 0) {E : HDiv k F} (hE : IsDivOf k F Y E) :
    E.sum (fun _ n => max 0 (-n)) ≤ (functionDegree₂ k F Y : ℤ) := by
  obtain ⟨⟨g, hg⟩, -, -, -, -, hdeg, -⟩ := V.CBaseT_base k F hF
  have hP : (poleDiv E).deg = E.sum (fun _ n => max 0 (-n)) := by
    unfold HDiv.deg poleDiv
    rw [Finsupp.sum_mapRange_index (fun V => by simp)]
    refine Finsupp.sum_congr fun V _ => ?_
    rw [hdeg V]; simp
  rw [← hP]
  by_cases h1 : 1 ≤ (poleDiv E).deg
  · have := fdeg_eq_deg_poleDivisor k F g (inferInstance) hF hg Y (poleDiv E) hY ⟨E, hE, rfl⟩ h1
    rw [← this]; rfl
  · have : (0 : ℤ) ≤ functionDegree₂ k F Y := Nat.cast_nonneg _
    omega


end PowerDifferenceZeroBound
end G
end PadicSections

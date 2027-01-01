import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part10
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part24.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part22
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part32
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FixedFieldCurve
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtensionStabilizers.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.X
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem le_of_sq_mul_le_one_of_mul_mul_eq_one {x y q w : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (q0 : 0 ≤ q) (w0 : 0 ≤ w) (a : x ^ 2 * q ≤ 1) (b : y ^ 2 * q ≤ 1) (c : w * x * y = 1) : q ≤ w := by
  have h : (x * y * q) ^ 2 ≤ 1 := by
    calc (x * y * q) ^ 2 = x ^ 2 * q * (y ^ 2 * q) := by ring
      _ ≤ 1 * 1 := mul_le_mul a b (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have h' := (sq_le_one_iff₀ (by positivity)).1 h
  calc q = w * (x * y * q) := by rw [← mul_assoc, ← mul_assoc, c, one_mul]
    _ ≤ w * 1 := mul_le_mul_of_nonneg_left h' w0
    _ = w := mul_one w
end ProPGrothendieck.MotivicMarkedExtensions.X

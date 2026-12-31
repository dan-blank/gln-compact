import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Statements.CanonicalModel.Basic
import AnabelianGeometry.Foundations.Statements.CanonicalModel.GaussRingDivisors
import AnabelianGeometry.Foundations.Algebra.PowerSeriesCharts.FractionFieldCoefficients
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.ThetaSeries
import AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.SplitPlaces
noncomputable section
open Classical
namespace PadicSections.G.RationalClosureTransport

theorem alg_eq {K : Type} [Field K] (a b : Algebra ℚ K) : a = b :=
  Algebra.algebra_ext a b fun r =>
    congrArg (fun f : ℚ →+* K => f r) (RingHom.ext_rat (@algebraMap ℚ K _ _ a) (@algebraMap ℚ K _ _ b))

theorem hA : Algebra.IsAlgebraic ℚ (PadicSections.G.HE.Cl ℚ) := by
  have h := AlgebraicClosure.isAlgebraic ℚ
  convert h
  all_goals first | exact alg_eq _ _ | rfl

end PadicSections.G.RationalClosureTransport

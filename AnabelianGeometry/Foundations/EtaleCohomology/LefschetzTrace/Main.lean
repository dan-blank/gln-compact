import Mathlib
import AnabelianGeometry.Foundations.EtaleCohomology.LefschetzTrace.ChosenPlaces
import AnabelianGeometry.Foundations.LFunctions.LogarithmicDerivative.GeometricSeries
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Main
import AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Constants
import AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section
namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

theorem natCast_prime_ne_zero_constField {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] (hpl : p ≠ l) :
    (l : kF (K := K) p) ≠ 0 := by
  intro e
  have : ((l : kF (K := K) p) : HE.Cl K) = 0 := by rw [e]; rfl
  push_cast at this
  rw [CharP.cast_eq_zero_iff (HE.Cl K) p] at this
  exact hpl ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 this)

end AffineCurveCorrespondences
end G
end PadicSections

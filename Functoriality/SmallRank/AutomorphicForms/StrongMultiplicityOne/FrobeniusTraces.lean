import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.EulerProducts
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
open Filter Topology
open scoped Classical
noncomputable section
namespace UnitaryTraceComparison.FrobeniusTraceMultiplicityOne
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicRepresentationsGL.EulerProductAnalysis
variable {W : AutomorphicData} {K : TotallyRealSubfield}
def HasPartialEulerPoleOrder (c : TotallyRealFieldFinitePlace K → ℕ → ℂ) (d : ℕ) : Prop := ∀ᶠ S : Finset (Pl K) in atTop, ∃ (L : ℝ → ℂ) (a : ℂ),
  a ≠ 0 ∧ (∀ s : ℝ, 1 < s → HasPartialEulerProduct c S s (L s)) ∧ Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ d * L s) (𝓝[>] 1) (𝓝 a)
theorem HasPartialEulerPoleOrder.add {c c' : TotallyRealFieldFinitePlace K → ℕ → ℂ} {d e} (a : HasPartialEulerPoleOrder c d) (b : HasPartialEulerPoleOrder c' e) : HasPartialEulerPoleOrder (c + c') (d + e) := by
  filter_upwards [a, b] with S ⟨L, c, hc, h1, h2⟩ ⟨L', c', hc', h1', h2'⟩
  refine ⟨L * L', c * c', mul_ne_zero hc hc', fun s hs => (h1 s hs).add (h1' s hs), ?_⟩
  convert h2.mul h2' using 2
  simp only [Pi.mul_apply]; ring
variable (lf : LocalFacts W) (af : AutFacts W)
include lf
include af
end UnitaryTraceComparison.FrobeniusTraceMultiplicityOne

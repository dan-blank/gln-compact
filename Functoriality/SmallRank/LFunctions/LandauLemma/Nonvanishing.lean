import Functoriality.SmallRank.LFunctions.LandauLemma.ExponentBound
open Filter Topology Complex ComplexConjugate
open scoped Classical
noncomputable section
namespace AutomorphicRepresentationsGL.LandauNonvanishing
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData SymmetricPowerDeduction.FamiliesAndTraces AutomorphicComparison EulerProductAnalysis Ex
variable {K : TotallyRealSubfield} {a b : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S : Finset (Pl K)} {x₀ : ℝ}
def sq (a : TotallyRealFieldFinitePlace K → ℕ → ℂ) : TotallyRealFieldFinitePlace K → ℕ → ℂ := fun v k => ((‖a v k‖ ^ 2 : ℝ) : ℂ)
structure Dg (a : TotallyRealFieldFinitePlace K → ℕ → ℂ) (S : Finset (Pl K)) (x₀ : ℝ) (A : ℂ → ℂ) : Prop where
  d : Differentiable ℂ A
  z : A 0 = 0
  sm : ∀ s : ℂ, x₀ < s.re → Summable (term (sq a) S s)
  e : ∀ s : ℂ, x₀ < s.re → A s = (s - 1) * EulerProductFunction (sq a) S s
variable {A B G Q : ℂ → ℂ} (x1 : 1 ≤ x₀) (hA : Dg a S x₀ A)
include x1 hA
end AutomorphicRepresentationsGL.LandauNonvanishing

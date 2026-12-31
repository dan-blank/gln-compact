import GaussianModel.Foundations.Laurent.Clifford.ConjugateFunctions
import GaussianModel.Foundations.Laurent.Clifford.TensorSquareSymbol

namespace GaussianFoundations.Laurent.Clifford
open GaussianFoundations.Lie TensorProduct
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {j : Irrep G → ℂ}
  {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] (e : OrthonormalBasis ι ℝ (Alg G)) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : Alg G →ₗ[ℝ] V →ₗ[ℝ] V)

noncomputable def first (v w : V) : Alg G := ∑ p, B (J (e p) v) w • e p

end GaussianFoundations.Laurent.Clifford

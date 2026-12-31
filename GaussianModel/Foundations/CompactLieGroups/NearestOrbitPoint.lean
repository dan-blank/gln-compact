import GaussianModel.Foundations.CompactLieGroups.SubgroupChains

noncomputable section
namespace GaussianFoundations.Lie
open NormedSpace Filter Topology Set Function Asymptotics
open scoped RealInnerProductSpace Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {π : G →* V →L[ℝ] V} (c : Continuous π) (v : V)
include c

theorem hasDerivAt_orbit (X : Alg G) (t : ℝ) : HasDerivAt (fun t : ℝ => π (Exp (t • X)) v) (π (Exp (t • X)) (diff π X v)) t := by
  simpa [map_Exp c] using (hasDerivAt_exp_smul_const (diff π X) t).clm_apply (hasDerivAt_const _ v)

end GaussianFoundations.Lie

import GaussianModel.SteinbergForms.Cycles.ScalarSections.UltraproductRanks
import GaussianModel.SteinbergForms.Minors.Modules.ForestSections
import GaussianModel.SteinbergForms.Minors.Modules.Hypotheses
import GaussianModel.SteinbergForms.Minors.Modules.Flat.StarFrame

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Finset SteinbergForms.Frame SteinbergForms.Lam.Diag
open SteinbergRankThree (AdicField)

variable [Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P V ι : Type} [MulAction G P]
  [Fintype V] [Fintype ι]

variable (K) in
theorem eventually_roomy [HasLabels K] : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, Roomy ⟨Lam.frames K, b, V⟩ := by
  obtain ⟨X, e, -, -, s, l⟩ := Lam.exists_variety K (Q := fun S => Lam.Sparse Lam.graphSpread S.nhd ∧ Lam.rate * Lam.unitThicknessEdgeWidthCost < S.bound)
    ((Lam.eventually_sparse _).mono fun _ s => (eventually_gt_atTop _).mono fun _ => .intro s)
  exact (eventually_smallSets_subset.2 (interior_mem_nhds.2 X.nhd_mem)).mono fun _ a => (eventually_gt_atTop _).mono fun _ b => ⟨X, e, s, l, a, b⟩

namespace Over
variable [IsRich Ω] {S : Variety Ω G P} [S.Smooth] (O : Over K S) {U : V → Frame Ω G P}

include O in
theorem tight : Tight S := have _ := O; S.tight

end Over
end SteinbergForms.Minors.Modules

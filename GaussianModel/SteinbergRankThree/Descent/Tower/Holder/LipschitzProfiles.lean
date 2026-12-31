import GaussianModel.SteinbergRankThree.Descent.Tower.Holder.Defs
import GaussianModel.SteinbergRankThree.Surface.Profile

noncomputable section
namespace Maass.Divisor
open SteinbergRankThree Filter Topology MeasureTheory Finset
open scoped Pointwise

variable {G : HaarGroup} {ι : Type} [Fintype ι] {V : Set G}

theorem Lipschitz.of_normed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ψ : Profile G} {f : G → E} {C : ℝ}
    (v : V ∈ 𝓝 1) (c : ContinuousOn f V) (p : 0 ≤ C) (h : ∀ x ∈ V, ∀ y ∈ V, ∀ u, ψ (u * x) ≤ ψ (u * y) + C * dist (f x) (f y)) : ψ.Lipschitz := by
  let e := (Module.finBasis ℝ E).equivFunL
  obtain ⟨K, k⟩ : ∃ K, AntilipschitzWith K e := ⟨_, e.antilipschitz⟩
  refine ⟨_, inferInstance, fun x => (C * K) • e (f x), V, v, by fun_prop, fun x a y b u => (h x a y b u).trans ?_⟩
  rw [dist_smul₀, Real.norm_of_nonneg (by positivity), mul_assoc]
  gcongr; exact k.le_mul_dist ..

variable {ψ : ι → Profile G} {ζ : Profile G}

end Maass.Divisor

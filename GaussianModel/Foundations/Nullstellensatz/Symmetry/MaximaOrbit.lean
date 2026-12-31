import GaussianModel.Foundations.Nullstellensatz.Symmetry.Defs

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Symmetry
open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (M : MatrixGroup G) (μ : Measure G) {β : ℝ} {ξ : M.E}

theorem peak (m : ξ - 1 ∈ M.normal) (l : 4 * M.κ * ‖ξ - 1‖ ≤ 1) (g) : ‖ξ - 1‖ ^ 2 + ‖M g - 1‖ ^ 2 / 2 ≤ ‖ξ - M g‖ ^ 2 := by
  rw [← sub_sub_sub_cancel_right ξ (M g) 1, norm_sub_sq_real (ξ - 1)]
  linear_combination 2 * (le_abs_self _).trans (M.normal_le m g) + ‖M g - 1‖ ^ 2 / 2 * l

variable [IsTopologicalGroup G] [BorelSpace G]

variable [CompactSpace G] [IsProbabilityMeasure μ]

variable [SecondCountableTopology G]

variable [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]

end GaussianFoundations.Nullstellensatz.Symmetry

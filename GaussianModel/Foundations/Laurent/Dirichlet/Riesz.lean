import GaussianModel.Foundations.Laurent.OperatorsAndLabels.LabelProducts

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet
open Set Function Filter Topology MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {u x y : ℝ}

theorem le_of_multiples (u : ℝ) (h : ∀ n : ℕ, n * x ≤ n * y + u) : x ≤ y := not_lt.1 fun l => by
  obtain ⟨n, k⟩ := exists_lt_nsmul (sub_pos.2 l) u
  rw [nsmul_eq_mul] at k; linarith [h n]

structure Central (ν : Measure G) : Prop extends IsProbabilityMeasure ν where
  conj (g : G) : ν.map (g * · * g⁻¹) = ν

end GaussianFoundations.Laurent.Dirichlet

import GaussianModel.Foundations.Motives.ArtinInduction.WeylMeasure
import GaussianModel.Foundations.Motives.ArtinInduction.Characters
import GaussianModel.Foundations.Statement.GaloisSystems

noncomputable section
namespace GaussianFoundations.Motives.Induction
open GaussianFoundations.Lie Set Filter MeasureTheory ComplexConjugate
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {g : G}

section
variable [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G} [IsFiniteMeasure ν] [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {I : Type}
  {χ : I → C(G, ℂ)}

namespace Characters
variable (h : Characters μ χ)
include h
set_option linter.unusedSectionVars false

theorem comm (i x y) : χ i (x * y) = χ i (y * x) := by
  obtain ⟨_, _, _, π, -, -, -, e⟩ := h.rep i
  simp [e, Matrix.trace_mul_comm (π x)]

theorem cyclic (i) : Cyclic (χ i) := fun g => by
  obtain ⟨_, _, _, π, -, -, -, e⟩ := h.rep i
  simpa [e] using trace_mem (π g)

end Characters
end

end GaussianFoundations.Motives.Induction

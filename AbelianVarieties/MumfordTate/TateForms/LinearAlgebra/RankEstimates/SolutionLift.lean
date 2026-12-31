import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.MinorsModIdeal

open Matrix Filter Topology Fintype NumberField
noncomputable section
namespace MumfordTateTateForms.N
open MumfordTateTateForms.Q MumfordTateTateForms.T


variable {k ι κ β : Type} [Field k] [Fintype ι] [Fintype κ] [Fintype β] {E : ℝ} {P : Matrix κ β k} {T : Matrix β β k} {Q : Matrix β ι k}
theorem Sol.mono {θ} {E' : ℝ} (h : Sol E P T Q θ) (l : E ≤ E') : Sol E' P T Q θ := by
  obtain ⟨h1, W, h2, h3⟩ := h
  exact ⟨by linarith, W, h2.trans l, h3.trans l⟩
end MumfordTateTateForms.N

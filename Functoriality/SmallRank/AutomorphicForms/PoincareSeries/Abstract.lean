import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.AbstractUnfolding
import Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
open MeasureTheory Filter
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.PoincareSeriesBound
open AbstractUnfolding
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Γ N : Subgroup H} [Countable Γ] {μ : Measure H}
  [μ.IsMulLeftInvariant] [SFinite μ] {ν : Measure N} [ν.IsMulLeftInvariant] [SFinite ν]
  [ν.IsInvInvariant] {E : Set N} {ι : Type} {r : ι → H} {m α : H → ℂ} {χ : N → ℂ}
theorem exists_repsOf (Γ U : Subgroup H) : ∃ (κ : Type) (r : κ → H), RepsOf Γ U r := by
  obtain ⟨Rp, h⟩ := exists_reps_left (U.subgroupOf Γ)
  refine ⟨Rp, fun i => i.1.1, fun i => i.1.2, fun γ hγ => ?_⟩
  obtain ⟨a, ⟨ha, x, hx, e⟩, hu⟩ := h ⟨γ, hγ⟩
  refine ⟨⟨a, ha⟩, ?_, fun b hb => Subtype.ext (hu b.1 ⟨b.2, ⟨γ, hγ⟩ * b.1⁻¹, hb, by simp⟩)⟩
  have : γ = x.1 * a.1 := congrArg Subtype.val e
  show γ * a.1⁻¹ ∈ U
  rw [this, mul_inv_cancel_right]; exact hx
end SymplecticTransfer.PoincareSeriesBound

import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.AbstractUnfolding
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Normed.Group.Tannery
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E6
open AbstractUnfolding
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Γ N : Subgroup H} [Countable Γ] {μ : Measure H}
  [μ.IsMulLeftInvariant] [SigmaFinite μ] {D : Set H} {ν : Measure N} [ν.IsMulLeftInvariant] [SFinite ν]
  [ν.IsInvInvariant] {E : Set N} {ι : Type} {r : ι → H}
theorem meas_lint {m : H → ℝ≥0∞} (hm : Measurable m) : Measurable fun h => ∫⁻ x, m (x.1 * h) ∂ν := by
  have hc : Continuous fun p : H × N => p.2.1 * p.1 := by fun_prop
  exact (hm.comp hc.measurable).lintegral_prod_right'
theorem summable_of_enorm {κ : Type} {f : κ → ℂ} {g : κ → ℝ≥0∞} (h : ∀ i, ‖f i‖ₑ ≤ g i)
    (hg : ∑' i, g i ≠ ∞) : Summable f :=
  Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1
    (ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum h)))
end SymplecticTransfer.E6

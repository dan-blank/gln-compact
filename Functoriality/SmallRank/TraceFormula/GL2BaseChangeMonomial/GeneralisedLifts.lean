import Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.DescendedForm
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Algebra.BigOperators.Field
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.Statement
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.SmoothVectors
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.DescentPointStabiliser
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.FreeActionOrbitIntegrals
section
open Finset
namespace CyclicBaseChange.E.DiagonalOrbitInvariants
variable {F : Type*} [NormedField F] [IsUltrametricDist F] {ι : Type*}

theorem norm_sum_le_of_forall_le₆ (s : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C) (h : ∀ m ∈ s, ‖f m‖ ≤ C) : ‖∑ m ∈ s, f m‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

end CyclicBaseChange.E.DiagonalOrbitInvariants
end
section
open Matrix Finset
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.DiagonalOrbitInvariants

section dom
variable {F : Type*} [NormedField F] [IsUltrametricDist F]
theorem dom {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → F) {i₀ : ι} (hi : i₀ ∈ s) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, i ≠ i₀ → ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i - f i₀‖ ≤ B := by
  rw [← add_sum_erase s f hi, add_sub_cancel_left]
  exact norm_sum_le_of_forall_le₆ _ _ hB fun m hm => h m (mem_of_mem_erase hm) (ne_of_mem_erase hm)
end dom

end CyclicBaseChange.E.DiagonalOrbitInvariants
end
end

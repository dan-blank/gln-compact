import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Descent
import GaussianModel.AllRanks.Variety.SolvingEquations

noncomputable section

namespace FormsAsCovers.Sheaf

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Polynomial Filter Topology Pigeon
open scoped Pointwise

namespace Pigeon

variable {K E A B β : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [Ring A] [Ring B] [Fintype β] {Y : Pads K E} {D : Val E → ℝ} {N W : Set Y.F}
  {U U₀ : Set (Set Y.F)} {δ ε ε' η : ℝ} {m R Z z₀ : ℕ} {T : Bool → Finset ℕ}

theorem tendsto_terms (h : Y.Axioms) {S : Set (ℕ → Y.F)} (f : S.Finite) (k : ∀ s ∈ S, UltraPower.mk late s ∈ Y.𝒜 D) :
    Tendsto (fun n => (· n) '' S) late (Y.sections D) := by
  induction S, f using Set.Finite.induction_on with
  | empty => exact Y.tendsto_sections.2 ⟨by simp, fun _ _ _ p => by simp [Pads.defect, excess_eq_zero, p.le]⟩
  | insert _ _ ih =>
    rw [Set.forall_mem_insert] at k
    simpa only [Set.image_insert_eq] using! Y.tendsto_union.comp ((h.mk_mem_iff.1 k.1).prodMk (ih k.2))

end Pigeon

end FormsAsCovers.Sheaf

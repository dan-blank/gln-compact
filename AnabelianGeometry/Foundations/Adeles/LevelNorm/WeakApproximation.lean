import Mathlib

namespace PadicSections
namespace G

variable {L : Type} [Field L]

theorem exists_uniform_bound_of_finset {α : Type} [DecidableEq α] (T : Finset α) (P : α → ℕ → Prop)
    (h : ∀ C ∈ T, ∃ R : ℕ, ∀ r ≥ R, P C r) : ∃ R : ℕ, ∀ C ∈ T, ∀ r ≥ R, P C r := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x T hx ih =>
    obtain ⟨R1, h1⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨R2, h2⟩ := ih (fun C hC => h C (Finset.mem_insert_of_mem hC))
    refine ⟨max R1 R2, fun C hC r hr => ?_⟩
    rcases Finset.mem_insert.1 hC with rfl | hC
    · exact h1 r (le_trans (le_max_left _ _) hr)
    · exact h2 C hC r (le_trans (le_max_right _ _) hr)

end G
end PadicSections

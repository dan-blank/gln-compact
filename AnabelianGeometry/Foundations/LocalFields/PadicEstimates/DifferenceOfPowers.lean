import Mathlib
noncomputable section
namespace PadicSections.G.SectionDatumSenTheory
open Polynomial

theorem pow_card_le_multiset_prod₄ (s : Multiset ℝ) (μ : ℝ) (hμ : 0 ≤ μ) (h : ∀ x ∈ s, μ ≤ x) :
    μ ^ Multiset.card s ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ, mul_comm]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    exact mul_le_mul ha hs (pow_nonneg hμ _) (hμ.trans ha)

end PadicSections.G.SectionDatumSenTheory

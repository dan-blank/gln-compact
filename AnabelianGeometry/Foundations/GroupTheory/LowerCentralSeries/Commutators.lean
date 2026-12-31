import AnabelianGeometry.Foundations.GroupTheory.LowerCentralSeries.GradedPieces

open scoped commutatorElement

namespace PadicSections
namespace G

theorem three_subgroup_lemma_mod_normal {G : Type} [Group G] (A B C N : Subgroup G) [N.Normal]
    (h1 : ⁅⁅B, C⁆, A⁆ ≤ N) (h2 : ⁅⁅C, A⁆, B⁆ ≤ N) : ⁅⁅A, B⁆, C⁆ ≤ N := by
  have key : ∀ X Y Z : Subgroup G, ⁅⁅X, Y⁆, Z⁆ ≤ N ↔
      ⁅⁅X.map (QuotientGroup.mk' N), Y.map (QuotientGroup.mk' N)⁆,
        Z.map (QuotientGroup.mk' N)⁆ = ⊥ := by
    intro X Y Z
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  rw [key] at h1 h2 ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

theorem commutator_lowerCentralSeries_le {G : Type} [Group G] (j i : ℕ) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries i, (⊤ : Subgroup G).lowerCentralSeries j⁆ ≤
      (⊤ : Subgroup G).lowerCentralSeries (i + j + 1) := by
  induction j generalizing i with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Subgroup.lowerCentralSeries_succ _ j, Subgroup.commutator_comm]
    apply three_subgroup_lemma_mod_normal
    · rw [Subgroup.commutator_comm (⊤ : Subgroup G), ← Subgroup.lowerCentralSeries_succ]
      have e : i + 1 + j + 1 = i + (j + 1) + 1 := by omega
      rw [← e]
      exact ih (i + 1)
    · have e : i + (j + 1) + 1 = i + j + 1 + 1 := by omega
      rw [e, Subgroup.lowerCentralSeries_succ _ (i + j + 1)]
      exact Subgroup.commutator_mono (ih i) le_rfl

def relativeCentralizer {G : Type} [Group G] (A M : Subgroup G) [A.Normal] [M.Normal] :
    Subgroup G where
  carrier := {x | ∀ a ∈ A, ⁅x, a⁆ ∈ M}
  one_mem' := by intro a _; simp [commutatorElement_one_left]
  mul_mem' := by
    intro x y hx hy a ha
    rw [commutatorElement_mul_left_eq_conj_mul]
    exact M.mul_mem (Subgroup.Normal.conj_mem inferInstance _ (hy a ha) x) (hx a ha)
  inv_mem' := by
    intro x hx a ha
    rw [commutatorElement_inv_left]
    have h : ⁅a, x⁆ ∈ M := by rw [← commutatorElement_inv]; exact M.inv_mem (hx a ha)
    simpa using Subgroup.Normal.conj_mem inferInstance _ h x⁻¹

instance relativeCentralizer_normal {G : Type} [Group G] (A M : Subgroup G) [A.Normal]
    [M.Normal] : (relativeCentralizer A M).Normal where
  conj_mem := by
    intro x hx t a ha
    have ha' : t⁻¹ * a * t ∈ A := by
      simpa using Subgroup.Normal.conj_mem inferInstance a ha t⁻¹
    have h := Subgroup.Normal.conj_mem inferInstance _ (hx _ ha') t
    rw [conjugate_commutatorElement] at h
    have e : t * (t⁻¹ * a * t) * t⁻¹ = a := by group
    rwa [e] at h

end G
end PadicSections

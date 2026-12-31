import GaussianModel.QuaternionForms.Complements.Fields.SpectralParts.Graphs

noncomputable section
namespace QuaternionForms.Text.Parts
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal Pointwise

section
variable {A : Type} [Ring A]

def prodTo (c : ℕ → A) : ℕ → A
  | 0 => 1
  | n + 1 => prodTo c n * c n

end

variable {E : Type} [VField E] {x e u : E} {s ε : ℝ} {g : 𝔖} {c : ℕ → E} {n k : ℕ} {U : Lat E} {L : ℕ → Lat E}

def sums (c : ℕ → E) : ℕ → Lat E
  | 0 => lat 1
  | n + 1 => sums c n ⊔ lat (prodTo c (n + 1))

theorem chain_sums (c : ℕ → E) : Chain (sums c) := ⟨monotone_nat_of_le_succ fun _ => le_sup_left, self_mem_lat 1, fun n =>
  n.rec ⟨1, rfl⟩ fun n ⟨m, e⟩ => (exists_isRow m (prodTo c (n + 1))).imp fun _ r => by rw [sums, e, lat_row r]⟩

theorem prodTo_mem (l : k ≤ n) : prodTo c k ∈ sums c n :=
  (chain_sums c).mono l (by cases k; exacts [self_mem_lat 1, Submodule.mem_sup_right (self_mem_lat _)])

def mulL (u : E) : E →ₗ[(𝒪 E)ᵐᵒᵖ] E := ⟨⟨(u * ·), mul_add u⟩, fun _ _ => (mul_assoc ..).symm⟩
theorem map_mulL : U.map (mulL u) = u • U := rfl

theorem step_quotient (c : ℕ → E) (N : Lat E) (k) : ∃ Y, lat 1 ≤ Y ∧
    Len (sums c (k + 1) ⊔ N) (sums c k ⊔ N) = Len (lat (c k)) Y ∧ share (sums c (k + 1) ⊔ N) (sums c k ⊔ N) = share (lat (c k)) Y := by
  refine ⟨(sums c k ⊔ N).comap (mulL (prodTo c k)), lat_le.2 (Submodule.mem_sup_left (mul_mem_lat (prodTo_mem le_rfl) v_one.ge)), ?_⟩
  rw [← Len.map_left, ← share_map_left, map_mulL, smul_lat, sums, sup_right_comm, sup_comm _ (lat _), Len.sup_self, share_sup_self]
  exact ⟨rfl, rfl⟩

structure IsCopies (c : ℕ → E) : Prop where
  mean : HasMean (c 0)
  shift : ∃ g : 𝔖, g • c = c ∘ .succ

namespace IsCopies
variable (H : IsCopies c)
include H

theorem copy (k) : ∃ g : 𝔖, c k = g • c 0 :=
  let ⟨g, e⟩ := H.shift; k.rec ⟨1, by simp⟩ fun k ⟨h, f⟩ => ⟨g * h, by rw [mul_smul, ← f]; exact (congrFun e k).symm⟩

theorem ne_top (n) : Len (sums c n) (lat 1) ≠ ∞ := by
  rw [← sums.eq_1 c, ← Len.sum_chain' (chain_sums c).mono, ENNReal.sum_ne_top]
  intro k _
  obtain ⟨⟨Y, l, a, -⟩, g, e⟩ := step_quotient c ⊥ k, H.copy k
  simp only [sup_bot_eq] at a
  exact ne_top_of_le_ne_top H.mean.pole (by grw [a, ← l, lat, lat, Len_span_one, e, pole_smul])

end IsCopies

end QuaternionForms.Text.Parts

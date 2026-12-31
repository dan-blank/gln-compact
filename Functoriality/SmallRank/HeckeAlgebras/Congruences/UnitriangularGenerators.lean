import Functoriality.SmallRank.HeckeAlgebras.Congruences.Statement

namespace CellEstimates.HeckeCongruences
open Finset Matrix

lemma super_elem {𝔸 : Type} [CommRing 𝔸] {n : ℕ} (p q : Fin (n + 1)) (y : 𝔸) :
    ∑ i : Fin n, (1 + Matrix.single p q y : Matrix _ _ 𝔸) i.castSucc i.succ =
      if (p : ℕ) + 1 = q then y else 0 := by
  have h1 : ∀ i : Fin n, (1 + Matrix.single p q y : Matrix _ _ 𝔸) i.castSucc i.succ =
      if p = i.castSucc ∧ q = i.succ then y else 0 := by
    intro i
    rw [Matrix.add_apply, Matrix.one_apply_ne (Fin.castSucc_lt_succ).ne, zero_add]; rfl
  simp_rw [h1]
  split_ifs with h
  · have hp : (p : ℕ) < n := by have := q.2; omega
    rw [sum_eq_single (⟨p, hp⟩ : Fin n)]
    · rw [if_pos]; exact ⟨Fin.ext rfl, Fin.ext h.symm⟩
    · intro b _ hb; rw [if_neg]; rintro ⟨h1, -⟩; exact hb (Fin.ext (by simp [h1]))
    · simp
  · refine sum_eq_zero fun i _ => if_neg ?_
    rintro ⟨rfl, rfl⟩; simp at h

end CellEstimates.HeckeCongruences

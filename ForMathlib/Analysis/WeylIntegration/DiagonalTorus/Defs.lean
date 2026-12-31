module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

open Matrix

noncomputable section

namespace Science.WeylIntegration

def diagU {n : ℕ} (z : Fin n → Circle) : unitaryGroup (Fin n) ℂ :=
  ⟨diagonal fun i => (z i : ℂ), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext i
    simp [Complex.mul_conj, Circle.normSq_coe]⟩

def suTorus (n : ℕ) : Subgroup (Fin n → Circle) where
  carrier := {z | ∏ i, z i = 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.mul_apply, Finset.prod_mul_distrib] at *
    rw [ha, hb, one_mul]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Pi.inv_apply, Finset.prod_inv_distrib] at *
    rw [ha, inv_one]

end Science.WeylIntegration

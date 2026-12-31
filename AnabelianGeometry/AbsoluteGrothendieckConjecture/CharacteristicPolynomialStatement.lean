import Mathlib

open Polynomial

namespace AbsoluteGrothendieck

def ultrametricUnitBallSubring (F : Type*) [NormedField F] [IsUltrametricDist F] : Subring F where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simpa using ha

def unitBallNormLeIdeal (F : Type*) [NormedField F] [IsUltrametricDist F] (ε : NNReal) :
    Ideal (ultrametricUnitBallSubring F) where
  carrier := {x | ‖(x : F)‖ ≤ ε}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact (IsUltrametricDist.norm_add_le_max (a : F) b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    have hc : ‖(c : F)‖ ≤ 1 := c.2
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hx

end AbsoluteGrothendieck

import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusSpanRoots

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def rt {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (p : ℕ) (hp : p.Prime) [CharP Ω p]
    (E : IntermediateField K Ω) : IntermediateField K Ω where
  carrier := {a | a ^ p ∈ E}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, mul_pow] at *
    exact E.mul_mem ha hb
  one_mem' := by simp only [Set.mem_ofPred_eq, one_pow]; exact E.one_mem
  add_mem' := by
    intro a b ha hb
    have := Fact.mk hp
    simp only [Set.mem_ofPred_eq, add_pow_char] at *
    exact E.add_mem ha hb
  zero_mem' := by simp only [Set.mem_ofPred_eq, zero_pow hp.ne_zero]; exact E.zero_mem
  algebraMap_mem' := by
    intro c
    simp only [Set.mem_ofPred_eq, ← map_pow]
    exact E.algebraMap_mem _
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, inv_pow] at *
    exact E.inv_mem ha

end PadicSections.G.FrobeniusSpanRoots

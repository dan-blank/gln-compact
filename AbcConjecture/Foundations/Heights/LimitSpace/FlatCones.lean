module

public import AbcConjecture.Foundations.Heights.LimitSpace.Defs
public import AbcConjecture.Foundations.Heights.Variables.MostPrimes
public import AbcConjecture.Foundations.Heights.ShearDivision.Residues

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

theorem lev_succ {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : lev a l = a l + lev a (l + 1) := by
  rw [lev, lev, ← Finset.sum_ite_eq_of_mem' Finset.univ l a (Finset.mem_univ l), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp
theorem lev_add {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : lev (a + a') l = lev a l + lev a' l := by
  rw [lev, lev, lev, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

end AbcFoundations.Heights

import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.Dilation
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Modulus

noncomputable section
namespace SteinbergRankThree.Separation
open Filter Topology MeasureTheory
open scoped Pointwise

variable [Datum] {N M : ℕ} {r s : ℝ} {i j : ℤ} {u u' : Addr} {c : Set Addr}

def levelCell (N : ℕ) (r : ℝ) : Set Addr := {u | u ∈ Addr.multiples N ∧ size u < r}

@[simp] theorem re_mem_levelCell {v} : re v ∈ levelCell N r ↔ ‖v‖ < r := by simp [levelCell]
@[simp] theorem neg_mem_levelCell : -u ∈ levelCell N r ↔ u ∈ levelCell N r := by simp [levelCell]
def dilSet (k : ℤ) (c : Set Addr) : Set Addr := {u | u * (dil ^ k).1.1 ∈ c}

@[simp] theorem dilSet_zero (c) : dilSet 0 c = c := by simp [dilSet]
end SteinbergRankThree.Separation

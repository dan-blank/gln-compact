module

public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Fiber
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.Periodicity
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.MeetProjection
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.CombinedBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
open HCone

variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}

theorem atSize_mono {s : Sc} {𝒮 : Fam A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : AtSize d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : AtSize d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩

theorem log_floor_exp_half_bounds {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ floorExpHalf z ∧ z / 2 - 1 ≤ Real.log (floorExpHalf z) ∧ Real.log (floorExpHalf z) ≤ z / 2 := by
  have h₁ : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hQ : 1 ≤ floorExpHalf z := Nat.le_floor (by exact_mod_cast h₁)
  have hQ' : (1 : ℝ) ≤ floorExpHalf z := by exact_mod_cast hQ
  refine ⟨hQ, ?_, (Real.log_le_iff_le_exp (by linarith)).2 (Nat.floor_le (by linarith))⟩
  rw [Real.le_log_iff_exp_le (by linarith), Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
  have h₂ : Real.exp (z / 2) < floorExpHalf z + 1 := Nat.lt_floor_add_one _
  nlinarith [Real.add_one_le_exp 1]

variable (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀

end AbcFoundations.JetTheory.Double

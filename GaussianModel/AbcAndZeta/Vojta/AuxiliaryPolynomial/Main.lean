import GaussianModel.AbcAndZeta.Vojta.AuxiliaryPolynomial.Poles
import ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet JetCount Fintype Real
open ENNReal (ofReal)
open scoped ENNReal

noncomputable section

variable {p m l n B i D θ M r : ℕ} {K ι σ : Type} [Field K] [Fintype ι]

namespace WittJet

variable (D θ M) in
def poleOrder (e : ι → ℤ) : ℤ := if e = 0 then 0 else D - ∑ j, min (θ * e j) (M * e j)

theorem poleOrder_le (e : ι → ℤ) : poleOrder D θ M e ≤ D - ∑ j, min (θ * e j) (M * e j) := by
  by_cases zero : e = 0 <;> simp [poleOrder, zero]

theorem natAbs_poleOrder_le (le : θ ≤ M) {e : ι → ℤ} (he : ∀ j, (e j).natAbs ≤ r) :
    (poleOrder D θ M e).natAbs ≤ D + r * (card ι * M) := by
  have each (j) : (min (θ * e j) (M * e j)).natAbs ≤ M * r := by
    grw [← he j]
    obtain eq | eq := min_choice (θ * e j) (M * e j) <;>
      simp [eq, Int.natAbs_mul, Nat.mul_le_mul_right, le]
  unfold poleOrder
  split_ifs
  · simp
  grw [Int.natAbs_sub_le, Int.natAbs_sum_le, each, mul_comm r]
  simp [mul_assoc]

variable [Fact p.Prime]

variable (p M r) in
structure IsAuxiliary (ψ : σ → ι → MvPolynomial ι (WittVector p K)) (a : σ → (ι → ℤ) → ℤ)
    (Q : JetRing K fun _ : ι ↦ m + 1) : Prop where
  ne_zero : Q ≠ 0
  degree_le : ∀ α ∈ Q.support, ∀ j, multidegree p α j ≤ M * p ^ m
  pole : ∀ s e, (∀ j, (e j).natAbs ≤ r) →
    HasPoleOrderLE p (a s e) e (pullback (fun _ ↦ m + 1) _ (ψ s) Q)

end WittJet

variable (hm : m = 2 ^ l) (hB : 0 < B) (margin : B ≤ 2 * i)
include hB

local notation "β" => log 2 / B
local notation "N" => card ι

namespace WittJet

variable [Fact p.Prime] [CharP K p] [DecidableEq ι] (hr : r < p)

local notation "E" c:max => gibbsMean p m β fun g ↦ Nat.cast (c - g)

include hm hr

include margin

end WittJet

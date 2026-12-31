import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements

noncomputable section
namespace ProPGrothendieck.MarkedLine
open NoncommPowerSeries
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] {n : ℕ}
def lengthFiltration₂ (μ : Q →* NoncommPowerSeries p n) (j : ℕ) : Subgroup Q where
  carrier := {q | μ q - 1 ∈ J p n j}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    have := add_mem (J_mul_right ha (μ b)) hb
    rwa [sub_mul, one_mul, sub_add_sub_cancel, ← map_mul] at this
  inv_mem' := fun {a} ha => by
    have := neg_mem (J_mul_left (μ a⁻¹) ha)
    rwa [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, neg_sub] at this
variable {μ : Q →* NoncommPowerSeries p n} {j : ℕ}
instance lengthFiltration_normal : (lengthFiltration₂ μ j).Normal := ⟨fun a ha g => by
  have := J_mul_right (J_mul_left (μ g) ha) (μ g⁻¹)
  rwa [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one] at this⟩
variable [TopologicalSpace Q] {x : Fin n → Q}
end ProPGrothendieck.MarkedLine

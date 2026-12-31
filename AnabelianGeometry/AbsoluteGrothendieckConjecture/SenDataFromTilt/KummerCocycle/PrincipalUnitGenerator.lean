import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.GaloisData
import Mathlib.RingTheory.ZMod.UnitsCyclic

noncomputable section

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem b_isUnit {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a - 1) : IsUnit a := by
  rw [PadicInt.isUnit_iff]
  obtain ⟨t, ht⟩ := ha
  have e : a = 1 + (p : ℤ_[p]) * t := by linear_combination ht
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have h1 : ‖(p : ℤ_[p]) * t‖ < ‖(1 : ℤ_[p])‖ := by
    rw [norm_mul, PadicInt.norm_p, norm_one]
    calc (p : ℝ)⁻¹ * ‖t‖ ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one t) (by positivity)
      _ < 1 := by rw [mul_one]; exact hp1
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne', max_eq_left h1.le, norm_one]

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

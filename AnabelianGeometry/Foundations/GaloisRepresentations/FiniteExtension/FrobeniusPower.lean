import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.RootsOfUnity
import AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusPowerCharpolyReduction

open Polynomial Matrix RootsOfUnityModPrimePower HR

variable (PP : ValuationSubring Qb) (p c : ℕ)

theorem val_pow_eq_one {b : Qb} {k : ℕ} (hk : 1 ≤ k) :
    PP.valuation (b ^ k) = 1 ↔ PP.valuation b = 1 := by
  rw [map_pow]
  have hk0 : k ≠ 0 := by omega
  constructor
  · intro h
    apply le_antisymm
    · exact (pow_le_one_iff_of_nonneg zero_le hk0).1 h.le
    · exact (one_le_pow_iff_of_nonneg zero_le hk0).1 h.ge
  · intro h; rw [h, one_pow]

theorem bound_pow {b : Qb} {Ne dH k : ℕ}
    (h : PP.valuation (b ^ Ne) ≤ PP.valuation ((p : Qb) ^ dH) ∨
      PP.valuation ((b ^ Ne)⁻¹) ≤ PP.valuation ((p : Qb) ^ dH)) :
    PP.valuation ((b ^ k) ^ Ne) ≤ PP.valuation ((p : Qb) ^ (dH * k)) ∨
      PP.valuation (((b ^ k) ^ Ne)⁻¹) ≤ PP.valuation ((p : Qb) ^ (dH * k)) := by
  rw [← pow_mul, mul_comm k Ne, pow_mul, pow_mul]
  rcases h with h | h
  · left
    have := pow_le_pow_left₀ zero_le h k
    rwa [← map_pow, ← map_pow] at this
  · right
    rw [← inv_pow]
    have := pow_le_pow_left₀ zero_le h k
    rwa [← map_pow, ← map_pow] at this

end FrobeniusPowerCharpolyReduction
end G
end PadicSections

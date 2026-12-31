import Mathlib
import AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Digits

noncomputable section

namespace PadicSections
namespace G
namespace UniformiserDigits

open PadicSections.G.RamifiedWittVectors

theorem zlt {G : Type} [LinearOrderedCommGroupWithZero G] {γ : G} (h0 : γ ≠ 0) (h1 : γ < 1)
    {a b : ℤ} (hab : a < b) : γ ^ b < γ ^ a := by
  have hk : γ ^ (b - a) < 1 := by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hab.le)
    rw [hk, zpow_natCast]
    exact pow_lt_one₀ zero_le h1 (by omega)
  have he : γ ^ b = γ ^ a * γ ^ (b - a) := by
    rw [← zpow_add₀ h0]; congr 1; ring
  rw [he]
  have hpos : 0 < γ ^ a := zero_lt_iff.2 (zpow_ne_zero a h0)
  calc γ ^ a * γ ^ (b - a) < γ ^ a * 1 := mul_lt_mul_of_pos_left hk hpos
    _ = γ ^ a := mul_one _

theorem zpow_le_zpow_of_lt_one_of_le₂ {G : Type} [LinearOrderedCommGroupWithZero G] {γ : G} (h0 : γ ≠ 0) (h1 : γ < 1)
    {a b : ℤ} (hab : a ≤ b) : γ ^ b ≤ γ ^ a := by
  rcases hab.eq_or_lt with h | h
  · rw [h]
  · exact (zlt h0 h1 h).le

variable {Ω : Type} [Field Ω] {p : ℕ} [Fact p.Prime]

end UniformiserDigits
end G
end PadicSections

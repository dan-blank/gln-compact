import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.LinearFactorRoots.NotPower
import AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.Lemmas

noncomputable section

namespace PadicSections
namespace G
namespace LinearFactorKummerExtension

open ConstantAutomorphismDegree LinearFactorNotPower Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem val_pow_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (x : Γ) (n : ℕ) (hn : n ≠ 0)
    (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le' hx hn).ne
  · exact hx
  · exact absurd h (one_lt_pow₀ hx hn).ne'

theorem val_eq_one {K : Type} [Field K] (w : ValuationSubring K) (x : K) (h1 : ¬ w.valuation x < 1)
    (h2 : ¬ w.valuation x⁻¹ < 1) : w.valuation x = 1 := by
  rw [not_lt] at h1 h2
  rw [map_inv₀] at h2
  have hx0 : w.valuation x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one h1)
  have h3 : w.valuation x ≤ 1 := by
    by_contra h
    push_neg at h
    have := inv_lt_one_of_one_lt₀ h
    exact absurd h2 (not_le.mpr this)
  exact le_antisymm h3 h1

theorem kSet_of_pow_one (u : HE.Cl (RatFunc (ZMod p))) (q : ℕ) (hq : 0 < q) (hu : u ^ q = 1) :
    u ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
  haveI : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  rw [kSet_iff]
  exact ⟨X ^ q - 1, monic_X_pow_sub_C 1 hq.ne', by simp [hu]⟩

end LinearFactorKummerExtension
end G
end PadicSections

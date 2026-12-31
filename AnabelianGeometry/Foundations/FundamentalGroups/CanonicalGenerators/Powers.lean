import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms
import AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.UnitsAndResidues
import AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.CanonicalCongruences
import AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.FiniteOrderAutomorphism

noncomputable section

namespace PadicSections
namespace G
namespace StabilizerPowerConstants

open B FrattiniFrame

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem stab_iff {W : towerPlace k L A l S} {σ : towerGaloisGroup₂ k L A l S} (hσ : σ ∈ twStab W) (a : twT k L A l S) :
    σ a ∈ W.1 ↔ a ∈ W.1 := hσ a

theorem valuation_pow_smul_div_sub_pow_lt_one (W : towerPlace k L A l S) (σ : towerGaloisGroup₂ k L A l S) (hσ : σ ∈ twStab W) {y : twT k L A l S}
    (hy : y ≠ 0) {ζ : twT k L A l S} (hζ1 : W.1.valuation ζ = 1) (hζσ : σ ζ = ζ)
    (h : W.1.valuation (σ y / y - ζ) < 1) (n : ℕ) :
    W.1.valuation ((σ ^ n) y / y - ζ ^ n) < 1 := by
  induction n with
  | zero => simp [div_self hy]
  | succ n ih =>
    have e1 : (σ ^ (n + 1)) y / y = σ ((σ ^ n) y / y) * (σ y / y) := by
      rw [pow_succ', AlgEquiv.mul_apply, map_div₀]
      field_simp
      rw [mul_div_cancel_right₀ _ (fun h0 => hy (σ.injective (h0.trans (map_zero σ).symm)))]
    have e2 : σ ((σ ^ n) y / y) - ζ ^ n = σ ((σ ^ n) y / y - ζ ^ n) := by
      rw [map_sub, map_pow, hζσ]
    have h2 : W.1.valuation (σ ((σ ^ n) y / y) - ζ ^ n) < 1 := by
      rw [e2]
      exact (valuation_aut_lt_one_iff₂ W.1 ⊤ σ (fun x _ => hσ x) (IntermediateField.mem_top)).2 ih
    rw [e1, pow_succ]
    exact valuation_mul_sub_mul_units_lt_one W.1 (by rw [map_pow, hζ1, one_pow]) hζ1 h2 h

theorem const_unit (W : towerPlace k L A l S) {c : k} (hc : c ≠ 0) (m : ℤ) :
    W.1.valuation (algebraMap L (twT k L A l S) (algebraMap k L c) ^ m) = 1 := by
  have := valuation_const_eq_one₅ ((algebraMap L (twT k L A l S)).comp (algebraMap k L)) W.1
    (fun c => W.2.2 c) hc
  rw [map_zpow₀]
  simp only [RingHom.comp_apply] at this
  rw [this, one_zpow]

theorem const_fix (σ : towerGaloisGroup₂ k L A l S) (c : k) (m : ℤ) :
    σ (algebraMap L (twT k L A l S) (algebraMap k L c) ^ m) =
      algebraMap L (twT k L A l S) (algebraMap k L c) ^ m := by
  rw [map_zpow₀, AlgEquiv.commutes]

end StabilizerPowerConstants
end G
end PadicSections

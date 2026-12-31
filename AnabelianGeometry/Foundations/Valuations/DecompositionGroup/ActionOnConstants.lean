import Mathlib
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyData
import AnabelianGeometry.Foundations.Families.UltraproductLimits.Isomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement
import AnabelianGeometry.Foundations.FieldTheory.KummerMatching.ConstantSubfield

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open B HR

variable {K : Type} [Field K] {p : ℕ}

theorem algebraicConstants_kF_eq [Fact p.Prime] [CharP (HE.Cl K) p] :
    kF (K := K) p = ConstantSubfieldAlgClosed.kSub (F := K) p := by
  unfold kF
  have : HE.kSet (K := K) p = (ConstantSubfieldAlgClosed.kSub (F := K) p : Set (HE.Cl K)) := rfl
  rw [this, Subfield.closure_eq]

theorem algebraicConstants_kSet' [Fact p.Prime] [CharP (HE.Cl K) p] {y : HE.Cl K} (hy : y ∈ kF (K := K) p) :
    y ∈ HE.kSet (K := K) p := by
  rw [algebraicConstants_kF_eq] at hy
  exact hy

theorem algebraicConstants_kSet [Fact p.Prime] [CharP (HE.Cl K) p] (x : kF (K := K) p) :
    (x : HE.Cl K) ∈ HE.kSet (K := K) p := algebraicConstants_kSet' x.2

theorem valuation_eq_one_of_mem_constants₂ (hp : p.Prime) (u : ValuationSubring (HE.Cl K)) {c : HE.Cl K}
    (hc : c ∈ HE.kSet (K := K) p) (h0 : c ≠ 0) : u.valuation c = 1 := by
  obtain ⟨n, hn, hcn⟩ := hc
  have h2 : 2 ≤ p ^ n := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  obtain ⟨m, hm⟩ : ∃ m, p ^ n = m + 2 := ⟨p ^ n - 2, by omega⟩
  have hc1 : c ^ (m + 1) = 1 := by
    have : c ^ (m + 1) * c = 1 * c := by rw [← pow_succ, one_mul, ← hm, hcn]
    exact mul_right_cancel₀ h0 this
  have hv : u.valuation c ^ (m + 1) = 1 := by rw [← map_pow, hc1, map_one]
  rcases lt_trichotomy (u.valuation c) 1 with h | h | h
  · exfalso
    have : u.valuation c ^ (m + 1) < 1 := pow_lt_one₀ zero_le h (by omega)
    rw [hv] at this; exact lt_irrefl _ this
  · exact h
  · exfalso
    have : 1 < u.valuation c ^ (m + 1) := one_lt_pow₀ h (by omega)
    rw [hv] at this; exact lt_irrefl _ this

end FamCut
end G
end PadicSections

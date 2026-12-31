import AnabelianGeometry.Foundations.Statements.MarkedLines.PlaceReduction
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.Statements
import AnabelianGeometry.Foundations.FundamentalGroups.CyclicCoverFiniteness.Statement

namespace PadicSections
namespace G
namespace FrobeniusValuationPowers

open Classical

theorem keep_pow {K : Type} [Field K] (g : HE.GK K) (u : ValuationSubring (HE.Cl K))
    (hg : ∀ a, g a ∈ u ↔ a ∈ u) (k : ℕ) : ∀ a, (g ^ k) a ∈ u ↔ a ∈ u := by
  induction k with
  | zero => intro a; simp
  | succ k ih => intro a; rw [pow_succ, AlgEquiv.mul_apply, ih, hg]

theorem fr_pow {K : Type} [Field K] (p : ℕ) (g : HE.GK K) (u : ValuationSubring (HE.Cl K)) (n : ℕ)
    (h : HE.Fr p g u n) (k : ℕ) (hk : 1 ≤ k) : HE.Fr p (g ^ k) u (n * k) := by
  obtain ⟨hn, hg, hv⟩ := h
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), keep_pow g u hg k, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction k with
  | zero => intro a ha; simpa using hv a ha
  | succ k ih =>
    intro a ha
    have hga : g a ∈ u := (hg a).mpr ha
    have e1 := ih (g a) hga
    have hq : (g ^ (k + 1 + 1)) a = (g ^ (k + 1)) (g a) := by
      rw [pow_succ, AlgEquiv.mul_apply]
    have hsplit : (g ^ (k + 1 + 1)) a - a ^ p ^ (n * (k + 1 + 1)) =
        ((g ^ (k + 1)) (g a) - (g a) ^ p ^ (n * (k + 1))) +
        ((g a) ^ p ^ (n * (k + 1)) - (a ^ p ^ n) ^ p ^ (n * (k + 1))) := by
      rw [hq, ← pow_mul, ← pow_add]
      ring_nf
    rw [hsplit]
    refine Valuation.map_add_lt _ e1 ?_
    have hd := sub_dvd_pow_sub_pow (⟨g a, hga⟩ : u) ⟨a ^ p ^ n, u.pow_mem ha _⟩ (p ^ (n * (k + 1)))
    obtain ⟨c, hc⟩ := hd
    have hc' : (g a) ^ p ^ (n * (k + 1)) - (a ^ p ^ n) ^ p ^ (n * (k + 1)) = (g a - a ^ p ^ n) * (c : HE.Cl K) := by
      have := congrArg (fun t : u => (t : HE.Cl K)) hc
      simpa using this
    rw [hc', map_mul]
    have hc1 : u.valuation (c : HE.Cl K) ≤ 1 := (u.valuation_le_one_iff _).mpr c.2
    calc u.valuation (g a - a ^ p ^ n) * u.valuation (c : HE.Cl K) ≤ u.valuation (g a - a ^ p ^ n) * 1 :=
          by gcongr
      _ = _ := mul_one _
      _ < 1 := hv a ha

end FrobeniusValuationPowers
end G
end PadicSections

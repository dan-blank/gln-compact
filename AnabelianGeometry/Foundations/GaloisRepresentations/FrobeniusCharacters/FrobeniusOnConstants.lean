import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (Cl K) p]

theorem valuation_of_mem_kSet (u : ValuationSubring (Cl K)) {x : Cl K} (hx : x ∈ kSet (K := K) p)
    (h0 : x ≠ 0) : u.valuation x = 1 := by
  obtain ⟨N, hN, hxN⟩ := hx
  have hp1 : 1 < p ^ N := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hk : x ^ (p ^ N - 1) = 1 := by
    have : x ^ (p ^ N - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel hp1.le, hxN, one_mul]
    exact mul_right_cancel₀ h0 this
  have hv : u.valuation x ^ (p ^ N - 1) = 1 := by rw [← map_pow, hk, map_one]
  have hne : p ^ N - 1 ≠ 0 := by omega
  rcases lt_trichotomy (u.valuation x) 1 with h | h | h
  · exact absurd hv (ne_of_lt (pow_lt_one₀ zero_le' h hne))
  · exact h
  · exact absurd hv (ne_of_gt (one_lt_pow₀ h hne))

end HE
end G
end PadicSections

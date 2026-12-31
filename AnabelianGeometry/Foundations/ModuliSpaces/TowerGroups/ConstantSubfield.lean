import AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.PairStatements
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.GeometricSubgroup

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
variable {p : ℕ} {K : Type} [Field K]

theorem pow_pow_mul_eq_self_of_pow_pow_eq₄ {R : Type} [Monoid R] {x : R} {n : ℕ} (h : x ^ p ^ n = x) (k : ℕ) : x ^ p ^ (n * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem sub_mem_constants₂ [Fact p.Prime] [CharP (HE.Cl K) p] {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p)
    (hy : y ∈ HE.kSet (K := K) p) : x - y ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [sub_pow_char_pow, pow_pow_mul_eq_self_of_pow_pow_eq₄ hxn, mul_comm, pow_pow_mul_eq_self_of_pow_pow_eq₄ hym]

theorem valuation_constant_eq_one₆ [Fact p.Prime] {u : ValuationSubring (HE.Cl K)} {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (h0 : x ≠ 0) :
    u.valuation x = 1 := by
  obtain ⟨n, hn, hxn⟩ := hx
  have hp : 2 ≤ p ^ n := by
    have := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  have hv0 : u.valuation x ≠ 0 := by simpa using h0
  have h1 : u.valuation x ^ (p ^ n - 1) = 1 := by
    have : u.valuation x ^ (p ^ n - 1) * u.valuation x = 1 * u.valuation x := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, ← map_pow, hxn]
    exact mul_right_cancel₀ hv0 this
  exact (pow_eq_one_iff.1 h1).resolve_right (by omega)

theorem add_mem_constants [Fact p.Prime] [CharP (HE.Cl K) p] {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p)
    (hy : y ∈ HE.kSet (K := K) p) : x + y ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [add_pow_char_pow, pow_pow_mul_eq_self_of_pow_pow_eq₄ hxn, mul_comm, pow_pow_mul_eq_self_of_pow_pow_eq₄ hym]

theorem mul_mem_constants {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p)
    (hy : y ∈ HE.kSet (K := K) p) : x * y ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [mul_pow, pow_pow_mul_eq_self_of_pow_pow_eq₄ hxn, mul_comm n m, pow_pow_mul_eq_self_of_pow_pow_eq₄ hym]

def constantsSubfieldCharP [Fact p.Prime] [CharP (HE.Cl K) p] : Subfield (HE.Cl K) where
  carrier := HE.kSet (K := K) p
  mul_mem' := mul_mem_constants
  one_mem' := ⟨1, le_rfl, one_pow _⟩
  add_mem' := add_mem_constants
  zero_mem' := ⟨1, le_rfl, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩
  neg_mem' := fun {x} hx => by
    have := sub_mem_constants₂ (K := K) ⟨1, le_rfl, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩ hx
    simpa using this
  inv_mem' := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := hx
    exact ⟨n, hn, by rw [inv_pow, hxn]⟩

theorem mem_constants_of_mem_constantField [Fact p.Prime] [CharP (HE.Cl K) p] {x : HE.Cl K} (hx : x ∈ kF (K := K) p) :
    x ∈ HE.kSet (K := K) p :=
  (Subfield.closure_le (t := constantsSubfieldCharP (K := K) (p := p))).2 (fun _ h => h) hx

end
end LabelledCurveModuli
end G
end PadicSections

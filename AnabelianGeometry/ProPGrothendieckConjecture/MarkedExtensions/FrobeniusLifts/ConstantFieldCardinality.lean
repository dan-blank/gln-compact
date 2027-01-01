import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.HyperbolicMarkedExtension
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.MovingCuspExistence
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusGroupData
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.FrobeniusLift.PowerMap

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] {p : ℕ} (hp : p.Prime) [CharP Ω p]
theorem apply_mem_iff_of_valuation_sub_pow_lt_one [Algebra K Ω] {x : Ω ≃ₐ[K] Ω} {A : ValuationSubring Ω} {q : ℕ} (h0 : q ≠ 0) (h : ∀ y ∈ A, A.valuation (x y - y ^ q) < 1) (a) : x a ∈ A ↔ a ∈ A := by
  refine ⟨fun m => by_contra fun n => ?_, fun m => by simpa using add_mem ((A.valuation_le_one_iff _).1 (h a m).le) (pow_mem m q)⟩
  have := A.valuation.map_add_lt (h _ ((A.mem_or_inv_mem a).resolve_left n)) (show A.valuation (a⁻¹ ^ q) < 1 by
    rw [map_pow, map_inv₀]; exact pow_lt_one₀ zero_le (inv_lt_one_of_one_lt₀ (not_le.1 ((A.valuation_le_one_iff a).not.2 n))) h0)
  rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ (by simpa [zero_lt_iff] using fun e : a = 0 => n (e ▸ zero_mem A))] at this
  exact this.not_ge ((A.valuation_le_one_iff _).2 m)
include hp
theorem exists_pow_prime_pow_eq_iff_zero_or_isOfFinOrder (y : Ω) : (∃ n, 1 ≤ n ∧ y ^ p ^ n = y) ↔ y = 0 ∨ IsOfFinOrder y := by
  have := Fact.mk hp
  refine ⟨fun ⟨n, a, b⟩ => or_iff_not_imp_left.2 fun z => isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ n - 1, Nat.sub_pos_of_lt (one_lt_pow₀ hp.one_lt (by omega)), mul_right_cancel₀ z (by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), b, one_mul])⟩, ?_⟩
  rintro (rfl | h)
  · exact ⟨1, le_rfl, by simp [hp.ne_zero]⟩
  refine ⟨_, Nat.totient_pos.2 h.orderOf_pos, (h.pow_eq_pow_iff_modEq.2 (Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.2 fun ⟨m, e⟩ => ?_))).trans (pow_one y)⟩
  have o := h.orderOf_pos
  have := Nat.le_of_dvd (by rw [e] at o; exact Nat.pos_of_mul_pos_left o) (orderOf_dvd_of_pow_eq_one (n := m) (frobenius_inj Ω p (by
    rw [frobenius_def, ← pow_mul, mul_comm, ← e, pow_orderOf_eq_one, map_one])))
  have := hp.two_le
  nlinarith
end ProPGrothendieck.MarkedExtensions₂.B

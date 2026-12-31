import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeActionStatement

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open Polynomial CellEstimates.ExpPolynomialsAndLatticeHeights

section
variable {r : ℕ} {B : Type} [AddCommGroup B] [Module ℂ B]

def tr {Z : Type} [AddCommGroup Z] (B : Type) [AddCommGroup B] [Module ℂ B] :
    Multiplicative Z →* Module.End ℂ (Z → B) where
  toFun t := LinearMap.funLeft ℂ B (· + t.toAdd)
  map_one' := by ext; simp
  map_mul' s t := by ext H z; simp [add_assoc, add_comm t.toAdd]

end

theorem logIrr : LogIrr := by
  intro p p' a b hp hp' hne ha hb ⟨t, ht⟩
  have l1 : 0 < Real.log (p ^ a : ℕ) :=
    Real.log_pos (by exact_mod_cast Nat.one_lt_pow ha.ne' hp.one_lt)
  have l2 : 0 < Real.log (p' ^ b : ℕ) :=
    Real.log_pos (by exact_mod_cast Nat.one_lt_pow hb.ne' hp'.one_lt)
  have t0 : 0 < t := by exact_mod_cast ht ▸ div_pos l1 l2
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr t0).le
  have e : Real.log ((p ^ a) ^ t.den : ℕ) = Real.log ((p' ^ b) ^ m : ℕ) := by
    rw [Nat.cast_pow _ t.den, Nat.cast_pow _ m, Real.log_pow, Real.log_pow]
    rw [Rat.cast_def, hm, div_eq_div_iff (by exact_mod_cast t.den_ne_zero) l2.ne'] at ht
    push_cast at ht ⊢; linarith
  have e' : (p ^ a) ^ t.den = (p' ^ b) ^ m := by
    have := Real.log_injOn_pos (by simp [hp.pos]) (by simp [hp'.pos]) e
    exact_mod_cast this
  have : p ∣ (p' ^ b) ^ m := e' ▸ dvd_pow (dvd_pow_self p ha.ne') t.den_ne_zero
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow this)))

end CellEstimates.MirabolicSeriesAndConstantTerms

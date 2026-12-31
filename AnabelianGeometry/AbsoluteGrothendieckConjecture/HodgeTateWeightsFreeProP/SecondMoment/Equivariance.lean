import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem smul_root_pow_eq_smul_of_cyclotomicChar_congr {n k : ℕ} {ζ : ℂ_[p]} (hζ : ζ ^ (p ^ n) = 1) (σ τ : padicInertiaSubgroup p)
    (h : (p : ℤ_[p]) ^ n ∣ inertiaCyclotomicCharVal p τ - (k : ℤ_[p]) * inertiaCyclotomicCharVal p σ) :
    ((σ : padicAbsGaloisGroup p) • ζ) ^ k = (τ : padicAbsGaloisGroup p) • ζ := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have eσ : inertiaCyclotomicCharVal p σ = (padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]) := rfl
  have eτ : inertiaCyclotomicCharVal p τ = (padicCyclotomicChar (τ : padicAbsGaloisGroup p) : ℤ_[p]) := rfl
  rw [eσ, eτ] at h
  rw [padicCyclotomicChar_cyc n ζ hζ, padicCyclotomicChar_cyc n ζ hζ, ← pow_mul]
  have hmod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % p ^ n) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m (p ^ n), pow_add, pow_mul, hζ, one_pow, one_mul]
  have hz : PadicInt.toZModPow n ((padicCyclotomicChar (τ : padicAbsGaloisGroup p) : ℤ_[p]) -
      (k : ℤ_[p]) * (padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
    exact Ideal.mem_span_singleton.2 h
  rw [map_sub, map_mul, map_natCast, sub_eq_zero] at hz
  rw [hmod, hmod ((PadicInt.toZModPow n (padicCyclotomicChar (τ : padicAbsGaloisGroup p) : ℤ_[p])).val)]
  congr 1
  refine (ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm, hz]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.UnitResidues
section
open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open EllipticTateModule (IsValuationRingOf normOfPlaceUnder)
noncomputable section
namespace TotallyRealModularity.P.H
variable {l : ℕ} {P : Ideal Zb}

theorem frob_pow {F : Fld} {φ : G} (hD : φ ∈ Dec P) (h : IsFrob F P φ) (m : ℕ) (x : Zb) :
    φ ^ m • x - x ^ (normOfPlaceUnder F P ^ m) ∈ P := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hm : φ ^ m ∈ Dec P := pow_mem hD m
    have a : φ ^ m • (φ • x - x ^ normOfPlaceUnder F P) ∈ P := by
      have := Ideal.smul_mem_pointwise_smul (φ ^ m) _ P (h.2 x)
      rwa [show φ ^ m • P = P from hm] at this
    have b : (φ ^ m • x) ^ normOfPlaceUnder F P - (x ^ normOfPlaceUnder F P ^ m) ^ normOfPlaceUnder F P ∈ P :=
      Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) (ih x)
    rw [smul_sub, smul_pow'] at a
    have := P.add_mem a b
    rw [pow_succ, mul_smul, pow_succ (normOfPlaceUnder F P), pow_mul]
    convert this using 1
    ring

end TotallyRealModularity.P.H
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open EllipticTateModule (IsValuationRingOf)
noncomputable section
namespace TotallyRealModularity.P
namespace H
variable {K : Type} [Field K]

theorem alg {ν α e β B c : K} (h0 : ν ≠ 0) (h1 : α ≠ 0) (h : e * β + B * ν = α * c + β) :
    (α * ν)⁻¹ * B = ν⁻¹ * ν⁻¹ * c + (1 - e) * (β * ν⁻¹ * (α * ν)⁻¹) := by
  have eB : B = (α * c + β - e * β) * ν⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ h0]; linear_combination h
  rw [eB]; field_simp; ring
end H
open H

end TotallyRealModularity.P
end
end

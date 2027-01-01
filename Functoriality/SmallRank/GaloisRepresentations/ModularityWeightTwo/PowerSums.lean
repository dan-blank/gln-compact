import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Functoriality.SmallRank.EllipticCurves.GaloisImage.BigImage
import Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open scoped Classical Matrix Pointwise nonZeroDivisors
open EllipticTateModule EllipticTateModule.ResidualFullImage
noncomputable section
namespace TotallyRealModularity.ResidualImagePowerSums

def ps {R : Type} [CommRing R] (a q : R) : ℕ → R
  | 0 => 2
  | 1 => a
  | n + 2 => a * ps a q (n + 1) - q * ps a q n

theorem ps_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a q : R) :
    ∀ n, f (ps a q n) = ps (f a) (f q) n
  | 0 => by simp only [ps]; exact map_ofNat f 2
  | 1 => rfl
  | n + 2 => by simp only [ps, map_sub, map_mul, ps_map f a q (n + 1), ps_map f a q n]

theorem ps_eq {R : Type} [CommRing R] (x y : R) : ∀ n, ps (x + y) (x * y) n = x ^ n + y ^ n
  | 0 => by simp only [ps]; norm_num
  | 1 => by simp [ps]
  | n + 2 => by simp only [ps, ps_eq x y (n + 1), ps_eq x y n]; ring

theorem ps_int {R : Type} [CommRing R] {a q : R} (ha : IsIntegral ℤ a) (hq : IsIntegral ℤ q) :
    ∀ n, IsIntegral ℤ (ps a q n)
  | 0 => by simpa [ps] using isIntegral_algebraMap (R := ℤ) (A := R) (x := 2)
  | 1 => ha
  | n + 2 => (ha.mul (ps_int ha hq (n + 1))).sub (hq.mul (ps_int ha hq n))

variable {l : ℕ} [Fact l.Prime]
theorem ez_eq_qP_of_isFrob {k : Fld} (_hk : FiniteDimensional ℚ k) {P : Ideal Zb} {φ : G} (hP : P.IsMaximal) (lP : (l : Zb) ∉ P)
    (hφ : IsFrob k P φ) : ((ez l φ : ℤ_[l]ˣ) : ℤ_[l]) = normOfPlaceUnder k P :=
  Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective ((LocalLiftingRing.B.eps_frob hP lP hφ).trans (by simp; rfl)))

variable {k M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]}
end TotallyRealModularity.ResidualImagePowerSums
end
end

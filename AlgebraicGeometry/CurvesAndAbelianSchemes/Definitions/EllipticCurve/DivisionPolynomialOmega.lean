import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import ForMathlib.Compatibility.MemLp
import Mathlib.Algebra.MvPolynomial.CommRing

open Polynomial
open scoped Polynomial.Bivariate

noncomputable section

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

def ψDbl (n : ℤ) : R[X][Y] :=
  complEDS₂ W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n

def twoω (n : ℤ) : R[X][Y] :=
  W.ψDbl n - W.ψ n * (C (C W.a₁) * W.φ n + C (C W.a₃) * W.ψ n ^ 2)

namespace Universal

abbrev Poly : Type := MvPolynomial (Fin 5) ℤ

def curve : WeierstrassCurve Poly :=
  ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩

def specialize (W : WeierstrassCurve R) : Poly →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]

lemma map_specialize : curve.map (specialize W) = W := by
  rcases W with ⟨a₁, a₂, a₃, a₄, a₆⟩
  simp [curve, specialize, WeierstrassCurve.map]

def halveCoeff (r : Poly) : Poly :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.mapRange (fun z : ℤ => z / 2) (by simp) (AddMonoidAlgebra.coeff r))

@[simp] lemma halveCoeff_zero : halveCoeff 0 = 0 := by
  simp [halveCoeff]

lemma coeff_halveCoeff (r : Poly) (m : Fin 5 →₀ ℕ) :
    MvPolynomial.coeff m (halveCoeff r) = MvPolynomial.coeff m r / 2 :=
  Finsupp.mapRange_apply (hf := by simp) ..

def halveCoefficients (p : Poly[X]) : Poly[X] :=
  ⟨AddMonoidAlgebra.ofCoeff (p.toFinsupp.coeff.mapRange halveCoeff halveCoeff_zero)⟩

@[simp] lemma coeff_halveCoefficients (p : Poly[X]) (i : ℕ) : (halveCoefficients p).coeff i = halveCoeff (p.coeff i) := by
  rcases p with ⟨f⟩
  simp [halveCoefficients, Polynomial.coeff]

@[simp] lemma halveCoefficients_zero : halveCoefficients 0 = 0 := by
  ext i
  simp

def halve (p : Poly[X][Y]) : Poly[X][Y] :=
  ⟨AddMonoidAlgebra.ofCoeff (p.toFinsupp.coeff.mapRange halveCoefficients halveCoefficients_zero)⟩

@[simp] lemma coeff_halve (p : Poly[X][Y]) (i : ℕ) : (halve p).coeff i = halveCoefficients (p.coeff i) := by
  rcases p with ⟨f⟩
  simp [halve, Polynomial.coeff]

lemma halveCoeff_two_mul (r : Poly) : halveCoeff (2 * r) = r := by
  ext m
  rw [coeff_halveCoeff, show (2 : Poly) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm,
    CompatibilityTheory.MvPolynomial.coeff_C_mul]
  exact Int.mul_ediv_cancel_left _ two_ne_zero

lemma halveCoefficients_two_mul (p : Poly[X]) : halveCoefficients (2 * p) = p := by
  ext i
  rw [coeff_halveCoefficients, show (2 : Poly[X]) = C 2 from (map_ofNat C 2).symm, coeff_C_mul,
    halveCoeff_two_mul]

lemma halve_two_mul (p : Poly[X][Y]) : halve (2 * p) = p := by
  ext i : 1
  rw [coeff_halve, show (2 : Poly[X][Y]) = C 2 from (map_ofNat C 2).symm, coeff_C_mul,
    halveCoefficients_two_mul]

end Universal

def ω (n : ℤ) : R[X][Y] :=
  (Universal.halve (Universal.curve.twoω n)).map (mapRingHom (Universal.specialize W))

lemma ψDbl_one : W.ψDbl 1 = W.ψ₂ :=
  complEDS₂_one ..

lemma twoω_one : W.twoω 1 = 2 * Y := by
  rw [twoω, ψDbl_one, ψ_one, φ_one, ψ₂, Affine.polynomialY]
  simp only [map_add, map_mul, map_ofNat]
  ring

lemma ω_eq_map_of_twoω_eq {n : ℤ} {q : Universal.Poly[X][Y]}
    (hq : Universal.curve.twoω n = 2 * q) :
    W.ω n = q.map (mapRingHom (Universal.specialize W)) := by
  rw [ω, hq, Universal.halve_two_mul]

lemma ω_one : W.ω 1 = Y := by
  rw [ω, twoω_one, Universal.halve_two_mul, Polynomial.map_X]

end WeierstrassCurve

end

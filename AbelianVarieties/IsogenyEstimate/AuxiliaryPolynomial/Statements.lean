import AbelianVarieties.IsogenyEstimate.Multiplicity.Statements
import AbelianVarieties.IsogenyEstimate.Elimination.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimate.G IsogenyEstimate.E

noncomputable section

abbrev IntPolynomialTenVariables : Type := MvPolynomial (Fin 10) ℤ

def ev {F : Type*} [CommRing F] (x : Fin 10 → F) : IntPolynomialTenVariables →+* F := (aeval x).toRingHom

def tPoly : IntPolynomialTenVariables := qVar 0 - yVar 0

def vPoly (μ c : ℕ) : IntPolynomialTenVariables :=
  C (μ.factorial : ℤ) * tPoly ^ (μ + 1) +
    ∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * gPoly μ (IsogenyEstimate.M.indexPQR i)

def X1 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (lam m : Fin 10 → IntPolynomialTenVariables),
    1024 ≤ δ → ∀ (Kf : Type) [Field Kf] [CharZero Kf] (η : Fin 10 → Kf), GenPt z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ N0 : IntPolynomialTenVariables, Lead w N0 → N0.totalDegree ≤ δ ^ 14 →
    tAt lam η ≠ 0 →
    (∀ (nu : AddValuation Kf (WithTop ℤ)) (π : Kf), IsPrimeVal (κ := initialCoordinateField z η) (η w) nu π →
      0 < nu (tAt lam η) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (gPoly (muE δ) i)) / ((muE δ).factorial : Kf)) ≤
          (((muE δ : ℕ) : ℤ) : WithTop ℤ)) →
    ∃ c : ℕ, c ≤ 3 * δ ^ 24 ∧ aeval η (bind₁ lam (vPoly (muE δ) c)) ≠ 0 ∧
      ∀ (nu : AddValuation Kf (WithTop ℤ)) (π : Kf), IsPrimeVal (κ := initialCoordinateField z η) (η w) nu π →
        0 < nu (aeval η N0) →
          nu (aeval η (bind₁ lam (vPoly (muE δ) c))) = min (nu (tAt lam η ^ (muE δ + 1)))
              (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu (aeval η (bind₁ lam (gPoly (muE δ) i)))) ∧
            nu (aeval η (bind₁ lam (vPoly (muE δ) c))) ≤ nu (tAt lam η ^ muE δ)

end

end IsogenyEstimate.X

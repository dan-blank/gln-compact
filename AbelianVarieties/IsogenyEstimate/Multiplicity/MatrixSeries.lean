import AbelianVarieties.IsogenyEstimate.Multiplicity.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace IsogenyEstimate.M.MatrixSeries

open MvPolynomial IsogenyEstimate IsogenyEstimate.M Finset

section
variable (k : Type) [CommRing k]

theorem e_X (i : Fin 5) : e k (X i) = ![0, 0, VariableP k ^ 2 - VariableQ k, 4 * (VariableP k * VariableQ k - VariableR k),
    6 * (VariableP k * VariableR k - VariableQ k ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, Pi.single_apply]

theorem h_X (i : Fin 5) : h k (X i) = ![0, 0, 2 * VariableP k, 4 * VariableQ k, 6 * VariableR k] i := by
  fin_cases i <;> simp [h, pderiv_X, Pi.single_apply]

theorem ff_X_eq (i : Fin 5) : ff k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [ff, pderiv_X, Pi.single_apply]

theorem e_X' (i : Fin 5) : e k (X i) = ![0, 0, X 2 ^ 2 - X 3, 4 * (X 2 * X 3 - X 4),
    6 * (X 2 * X 4 - X 3 ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, VariableP, VariableQ, VariableR]

theorem h_X' (i : Fin 5) : h k (X i) = ![0, 0, 2 * X 2, 4 * X 3, 6 * X 4] i := by
  fin_cases i <;> simp [h, pderiv_X, VariableP, VariableQ, VariableR]

theorem ff_X_eq_vec (i : Fin 5) : ff k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [ff, pderiv_X]

theorem derivation_ofNat_eq_zero₂ (δ : Derivation k (FiveVariablePolynomialRing k) (FiveVariablePolynomialRing k)) (n : ℕ) [n.AtLeastTwo] :
    δ (OfNat.ofNat n : FiveVariablePolynomialRing k) = 0 := by
  rw [← Nat.cast_ofNat (R := FiveVariablePolynomialRing k)]
  exact δ.map_natCast _

theorem d2 (δ : Derivation k (FiveVariablePolynomialRing k) (FiveVariablePolynomialRing k)) : δ 2 = 0 := derivation_ofNat_eq_zero₂ k δ 2
theorem d4 (δ : Derivation k (FiveVariablePolynomialRing k) (FiveVariablePolynomialRing k)) : δ 4 = 0 := derivation_ofNat_eq_zero₂ k δ 4
theorem d6 (δ : Derivation k (FiveVariablePolynomialRing k) (FiveVariablePolynomialRing k)) : δ 6 = 0 := derivation_ofNat_eq_zero₂ k δ 6

end

end IsogenyEstimate.M.MatrixSeries

namespace IsogenyEstimate.M

open MvPolynomial IsogenyEstimate Finset IsogenyEstimate.M.MatrixSeries

theorem M1d_holds : M1d := by
  intro k _
  simp only [VectorFieldMatrix, V, indexPQR, Matrix.det_fin_three, Matrix.of_apply]
  simp [e_X, h_X, ff_X_eq, D2]
  ring

end IsogenyEstimate.M

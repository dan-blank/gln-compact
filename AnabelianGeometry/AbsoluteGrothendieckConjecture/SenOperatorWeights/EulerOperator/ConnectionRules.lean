import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafCocycles
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.PartialDerivatives

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ}

theorem fractionCoord_eq_X_zero : sK m CC = ik (X 0) := rfl
theorem sK_ne : sK m CC ≠ 0 := toFraction_ne_zero fun h0 => by
  have := congrArg (pderiv (R := CC) (0 : Fin (m + 1))) h0
  rw [pderiv_X_self, map_zero] at this
  exact one_ne_zero this

theorem fractionEuler_pow_succ (w : Fin (m + 1) → ℤ) (x : LeafSeriesFractionField m CC) (n : ℕ) :
    EulerDerivationFractionField w (x ^ (n + 1)) = ((n + 1 : ℕ) : LeafSeriesFractionField m CC) * x ^ n * EulerDerivationFractionField w x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, fractionEuler_mul, ih]
    push_cast
    ring

theorem fractionEuler_sK_pow (w : Fin (m + 1) → ℤ) (hw : w 0 = 1) (n : ℕ) :
    EulerDerivationFractionField w (sK m CC ^ n) = (n : LeafSeriesFractionField m CC) * sK m CC ^ n := by
  cases n with
  | zero => simp [fractionEuler_one]
  | succ k => rw [fractionEuler_pow_succ, fractionEuler_sK w hw]; ring

theorem fractionEuler_div (w : Fin (m + 1) → ℤ) (x y : LeafSeriesFractionField m CC) :
    EulerDerivationFractionField w (x / y) = (EulerDerivationFractionField w x * y - x * EulerDerivationFractionField w y) / y ^ 2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [fractionEuler_zero]
  rw [div_eq_mul_inv, fractionEuler_mul, fractionEuler_inv]
  field_simp
  ring

theorem fractionEuler_comm_of_extends_twist (w : Fin (m + 1) → ℤ) (γ : CC →+* CC) (u : Fin (m + 1) → CC) (γK : LeafSeriesFractionField m CC →+* LeafSeriesFractionField m CC)
    (hγ : ∀ g, γK (ik g) = ik (tw γ u g)) (x : LeafSeriesFractionField m CC) : γK (EulerDerivationFractionField w x) = EulerDerivationFractionField w (γK x) := by
  obtain ⟨a, s, hs, hx⟩ := exists_ne_zero_mul_eq_of_fractionField x
  rw [← eq_div_iff (toFraction_ne_zero hs)] at hx
  subst hx
  simp only [map_div₀, fractionEuler_div, fractionEuler_toFraction, map_sub, map_mul, map_pow, hγ, twist_seriesEuler_comm]

variable (L : LeafModule₂ p CC m h R f)

theorem sK_smul_nabla_eq_theta (ψ : Fin R → LeafSeriesFractionField m CC) : sK m CC • L.na ψ = L.LeafThetaConnection ψ := by
  rw [LeafModule₂.na, smul_smul, mul_inv_cancel₀ sK_ne, one_smul]

theorem nabla_row_sub (ψ φ : Fin R → LeafSeriesFractionField m CC) : L.na (ψ - φ) = L.na ψ - L.na φ := by
  simp only [LeafModule₂.na, rowTheta_sub, smul_sub]

end
end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf

import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LeafStatements

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix Finset
open scoped Classical
variable {k : Type} [Field k] {α β κ : k} {r s t : ℕ} {f g : PolynomialPowerSeries k⟦X⟧}
theorem polynomialPowerSeries_ext_cf (h : ∀ i n j, cf i n j f = cf i n j g) : f = g := by ext j n i; exact h i n j
theorem coeff_coeff_dw (f : PolynomialPowerSeries k⟦X⟧) (n j) : (coeff j (dw f)).coeff n = derivative (R := k) ((coeff j f).coeff n) := by
  rw [dw, coeff_mk, Polynomial.coeff_sum, Polynomial.sum, sum_eq_single n (fun b _ o => Polynomial.coeff_monomial_of_ne _ o.symm) fun o => by simp [Polynomial.notMem_support_iff.1 o], Polynomial.coeff_monomial_same]
theorem coeff_coeff_smul (c : k) (f : PolynomialPowerSeries k⟦X⟧) (n j) : (coeff j (c • f)).coeff n = c • (coeff j f).coeff n := Polynomial.coeff_smul c (coeff j f) n
def aw : PolynomialPowerSeries k⟦X⟧ →ₗ[k] PolynomialPowerSeries k⟦X⟧ := ⟨⟨(X * dw ·), fun f g => by rw [← mul_add]; congr 1; ext1; ext1; simp [coeff_coeff_dw]⟩, fun c f => by
  refine (congrArg (X * ·) ?_).trans (mul_smul_comm ..); ext1; ext1; rw [coeff_coeff_dw, coeff_coeff_smul, coeff_coeff_smul, coeff_coeff_dw, Derivation.map_smul]; rfl⟩
theorem cf_D0₂ (i n j) : cf i n j (D0 α β f) = (i * α + j * β) * cf i n j f + (n + 1) * cf i (n + 1) j f := by
  have : coeff i ((coeff j (C (Polynomial.C (C α * X)) * dw f)).coeff n) = i * α * cf i n j f := by
    rw [coeff_C_mul, Polynomial.coeff_C_mul, coeff_coeff_dw, mul_assoc, coeff_C_mul]
    cases i <;> simp [coeff_succ_X_mul, coeff_derivative, cf]; ring
  simp only [cf, D0, WeightedDerivative, map_add, Polynomial.coeff_add, coeff_mk, Polynomial.coeff_smul, Polynomial.coeff_derivative, smul_eq_mul] at this ⊢
  rw [this, ← map_natCast (C (R := k)) j, ← map_mul, coeff_C_mul, ← Nat.cast_succ, ← map_natCast (C (R := k)), coeff_mul_C]; push_cast; ring
def cl (i n j : ℕ) : PolynomialPowerSeries k⟦X⟧ →ₗ[k] k := ⟨⟨cf i n j, fun _ _ => by simp [cf]⟩, fun _ _ => by simp [cf, coeff_coeff_smul]⟩
theorem cf_eq_cl (i n j) (f : PolynomialPowerSeries k⟦X⟧) : cf i n j f = cl i n j f := rfl
variable (α β) in
def a0 : PolynomialPowerSeries k⟦X⟧ →ₗ[k] PolynomialPowerSeries k⟦X⟧ := ⟨⟨D0 α β, fun f g => polynomialPowerSeries_ext_cf fun i n j => by rw [cf_eq_cl _ _ _ (_ + _), map_add]; simp only [← cf_eq_cl, cf_D0₂]; simp only [cf_eq_cl, map_add]; ring⟩,
  fun c f => polynomialPowerSeries_ext_cf fun i n j => by rw [cf_eq_cl _ _ _ (_ • D0 _ _ _), map_smul]; simp only [← cf_eq_cl, cf_D0₂]; simp only [cf_eq_cl, map_smul, smul_eq_mul, RingHom.id_apply]; ring⟩
variable {μ : Fin r → k} {ν : Fin s → k} {ω : Fin t → k} {B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)} {A : Matrix (Fin s) (Fin s) (PolynomialPowerSeries k⟦X⟧)} {p : Matrix (Fin r) (Fin s) (PolynomialPowerSeries k⟦X⟧)}
variable (α β μ ν B A p) in
def IntertwinesOperatorPairs : Prop := Tm α β 0 μ ν p = 0 ∧ p * A = B * p + p.map aw
end ProPGrothendieck.SO.P

import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LeafStatements

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix Finset
open scoped Classical
variable {k : Type} [Field k] {α β κ : k} {r s t : ℕ} {f g : PolynomialPowerSeries k⟦X⟧}
theorem coeff_coeff_dw (f : PolynomialPowerSeries k⟦X⟧) (n j) : (coeff j (dw f)).coeff n = derivative (R := k) ((coeff j f).coeff n) := by
  rw [dw, coeff_mk, Polynomial.coeff_sum, Polynomial.sum, sum_eq_single n (fun b _ o => Polynomial.coeff_monomial_of_ne _ o.symm) fun o => by simp [Polynomial.notMem_support_iff.1 o], Polynomial.coeff_monomial_same]
theorem coeff_coeff_smul (c : k) (f : PolynomialPowerSeries k⟦X⟧) (n j) : (coeff j (c • f)).coeff n = c • (coeff j f).coeff n := Polynomial.coeff_smul c (coeff j f) n
def aw : PolynomialPowerSeries k⟦X⟧ →ₗ[k] PolynomialPowerSeries k⟦X⟧ := ⟨⟨(X * dw ·), fun f g => by rw [← mul_add]; congr 1; ext1; ext1; simp [coeff_coeff_dw]⟩, fun c f => by
  refine (congrArg (X * ·) ?_).trans (mul_smul_comm ..); ext1; ext1; rw [coeff_coeff_dw, coeff_coeff_smul, coeff_coeff_smul, coeff_coeff_dw, Derivation.map_smul]; rfl⟩
variable {μ : Fin r → k} {ν : Fin s → k} {ω : Fin t → k} {B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)} {A : Matrix (Fin s) (Fin s) (PolynomialPowerSeries k⟦X⟧)} {p : Matrix (Fin r) (Fin s) (PolynomialPowerSeries k⟦X⟧)}
end ProPGrothendieck.SO.P

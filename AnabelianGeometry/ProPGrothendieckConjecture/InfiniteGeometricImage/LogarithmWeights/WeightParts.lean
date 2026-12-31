import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LeafStatements
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
variable {k : Type} [Field k] {α β : k} {f g : PolynomialPowerSeries k⟦X⟧} {i n j N : ℕ}
def kc (i n j : ℕ) : PolynomialPowerSeries k⟦X⟧ →ₗ[k] k := ⟨⟨cf i n j, fun _ _ => by simp [cf]⟩, fun c f => by simp [cf, show coeff j (c • f) = c • coeff j f from rfl]⟩
theorem polynomialPowerSeries_coeff_ext (h : ∀ i n j, cf i n j f = cf i n j g) : f = g := PowerSeries.ext fun j => Polynomial.ext fun n => PowerSeries.ext fun i => h i n j
@[simp] theorem polynomialPowerSeries_coeff_add : cf i n j (f + g) = cf i n j f + cf i n j g := (kc i n j).map_add f g
@[simp] theorem polynomialPowerSeries_coeff_neg : cf i n j (-f) = -cf i n j f := (kc i n j).map_neg f
theorem polynomialPowerSeries_coeff_mul : cf i n j (f * g) = ∑ c ∈ Finset.HasAntidiagonal.antidiagonal j, ∑ b ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal i, cf a.1 b.1 c.1 f * cf a.2 b.2 c.2 g := by
  simp only [cf, coeff_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_mul, map_sum]
variable {r s : ℕ} {μ : Fin r → k} {ν : Fin s → k}
end ProPGrothendieck.SO.P

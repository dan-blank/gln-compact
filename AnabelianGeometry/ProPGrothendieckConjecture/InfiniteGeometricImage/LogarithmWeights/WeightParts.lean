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
def mu (c : ℕ → ℕ → k) (f : PolynomialPowerSeries k⟦X⟧) : PolynomialPowerSeries k⟦X⟧ := mk fun j => (coeff j f).sum fun n a => .monomial n (mk fun i => c i j * coeff i a)
theorem HasOrderAtLeast.mul {M : ℕ} (a : HasOrderAtLeast N f) (b : HasOrderAtLeast M g) : HasOrderAtLeast (N + M) (f * g) := fun i n j l => polynomialPowerSeries_coeff_mul.trans (Finset.sum_eq_zero fun c u => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun e w => by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at u w
  rcases lt_or_ge (e.1 + c.1) N with o | o
  · rw [a _ _ _ o, zero_mul]
  · rw [b _ _ _ (by omega), mul_zero])
variable {r s : ℕ} {μ : Fin r → k} {ν : Fin s → k}
end ProPGrothendieck.SO.P

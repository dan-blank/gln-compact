import GaussianModel.Arakelov.HermitianLineBundles.Main
import GaussianModel.Arakelov.MatrixModules.KoszulExactness

noncomputable section
namespace Arakelov.Locus
open Filter Finset Real
variable {σ ι A : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℂ A] (Y : Locus σ ι A) (τ : Maass.Scale) {r : ℕ}

instance (D) : SumClosed (Y.Small (τ := τ) D) := ⟨.congr, .neg, fun p h => .long_sum p (by simpa using! h)⟩

abbrev small : Forms τ A (MetrisedLineBundle σ ι) := { deg := Y.Small, one := .one, mul := .mul }

variable (A) in
def varpi (b : ℝ) (i : τ) : A := algebraMap ℂ A (exp (-b * τ.N i))

variable {Y τ}

theorem small_varpi (b) : Y.Small (.const (-b)) (varpi A τ b) := .of_sec (.of_forall fun _ => (Sec.number (Complex.norm_of_nonneg (exp_nonneg _)).le).cast)

theorem varpi_add (a b) : varpi A τ (a + b) = varpi A τ a * varpi A τ b := funext (by simp [varpi, add_mul, Complex.exp_add, mul_comm])

theorem varpi_nsmul (n : ℕ) (b) : varpi A τ (n * b) = varpi A τ b ^ n := funext (by simp [varpi, ← map_pow, ← Complex.exp_nat_mul, mul_assoc])

variable {x : Fin (r + 1) → τ → A} (h : Y.IsAxes x)

end Arakelov.Locus

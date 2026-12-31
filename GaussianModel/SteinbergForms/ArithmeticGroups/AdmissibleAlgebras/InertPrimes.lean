import GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.LocalNorms
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.PadicCompletion

noncomputable section
namespace SteinbergForms.Hasse
open NumberField IsDedekindDomain Ideal
open GaussianFoundations.Ideles hiding ord
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {p n : ℕ} [prime : Fact p.Prime] {σ : Gal(K/F)} {v : Place F}

def IsFrobenius (p : ℕ) (σ : K → K) : Prop := ∀ x, IsIntegral ℤ x → IsIntegral ℤ ((σ x - x ^ p) / p)

end SteinbergForms.Hasse

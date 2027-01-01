import GaussianModel.FormsAsCovers.Correspondence.Main
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Hypotheses

open Filter Complex ComplexConjugate AutomorphicGLn.Statement FormsAsCovers.Close.Spectrum

noncomputable section
namespace GeneralLinearForms.Link.R

section
variable {k : Type} [Field k] [NumberField k]
def Eig (a : Place k → Multiset ℂ) : Prop := ∃ n ≥ 1, ∃ f : FormsOfAllRanks.Statement.Eigenform n k, ∀ᶠ v in cofinite, a v = FormsAsCovers.Statement.params f v
def Sum (a : Place k → Multiset ℂ) : Prop := ∃ l : Multiset (Place k → Multiset ℂ), (∀ c ∈ l, Eig c) ∧ ∀ᶠ v in cofinite, a v = l.bind (· v)
end

end GeneralLinearForms.Link.R

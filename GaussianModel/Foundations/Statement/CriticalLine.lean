import GaussianModel.Foundations.Statement.HeckeRiemannHypothesis

noncomputable section
namespace GaussianFoundations.Statement
open NumberField Complex ComplexConjugate
variable {K : Type} [Field K] [NumberField K]

open Classical in
def Hecke.completed (ψ : Hecke K) (s : ℂ) : ℂ := (((discr K).natAbs * ψ.𝔪.absNorm : ℕ) : ℂ) ^ (s / 2) *
  (∏ v : InfinitePlace K, if v.IsReal then Gammaℝ (s + ((ψ.n v).natAbs % 2 : ℕ) - ψ.t v * I) else Gammaℂ (s + ((ψ.n v).natAbs - ψ.t v * I) / 2)) *
    ∑' 𝔞 : Ideal (𝓞 K), ψ.χ 𝔞 / (𝔞.absNorm : ℂ) ^ s

end GaussianFoundations.Statement

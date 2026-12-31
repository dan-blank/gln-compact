import Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain Matrix Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GaloisDescentGLN

section one
variable {E : Type} [Field E] [NumberField E]
variable (Ω : Type) [Field Ω] [Algebra E Ω]
def frob (v : Pl E) : Ω ≃ₐ[E] Ω := Classical.epsilon fun σ => ∃ P : Ideal (𝓞 Ω), P.IsPrime ∧
  P.under (𝓞 E) = v.asIdeal ∧ ∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P
variable {Ω}
end one

end GaloisDescentGLN

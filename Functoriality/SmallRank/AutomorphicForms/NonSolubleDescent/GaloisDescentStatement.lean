import Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain Matrix Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GaloisDescentGLN

abbrev Par (E : Type) [Field E] [NumberField E] := Pl E → Multiset ℂ

section one
variable {E : Type} [Field E] [NumberField E]
variable (Ω : Type) [Field Ω] [Algebra E Ω]
def frob (v : Pl E) : Ω ≃ₐ[E] Ω := Classical.epsilon fun σ => ∃ P : Ideal (𝓞 Ω), P.IsPrime ∧
  P.under (𝓞 E) = v.asIdeal ∧ ∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P
variable {Ω}
variable (E Ω) in
structure Artin where
  d : ℕ
  pos : 0 < d
  ρ : (Ω ≃ₐ[E] Ω) →* GL (Fin d) ℂ
  cont : Continuous ρ
  irr : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ σ, ∀ y ∈ W, (ρ σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤
def Artin.par (θ : Artin E Ω) : Par E := fun v => (θ.ρ (frob Ω v)).val.charpoly.roots
end one

end GaloisDescentGLN

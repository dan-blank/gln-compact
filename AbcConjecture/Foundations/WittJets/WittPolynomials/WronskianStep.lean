module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialRepresentations

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

variable (p) in
def DerivativeIdeal₂ (c : ℝ) (Q : O K dep) : Ideal (O K dep) := Ideal.span {x | ∃ I : Mon dep, deg p 1 I ≤ c ∧ x = D p K I Q}

end AbcFoundations.WittJets.WittPolynomials

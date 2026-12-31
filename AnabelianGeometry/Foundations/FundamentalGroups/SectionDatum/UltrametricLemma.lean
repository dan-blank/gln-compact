import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.CyclotomicField
noncomputable section
open Classical Finset Filter MvPolynomial
namespace PadicSections.G.CyclotomicNodeFunctions
section B
variable {C : Type} [NormedField C]
abbrev BivariatePolynomial (C : Type) [NormedField C] := MvPolynomial (Fin 2) C
def NewtonBasisPolynomial (t : ℕ → C) (i : ℕ) (j : Fin 2) : BivariatePolynomial C := ∏ s ∈ range i, (X j - MvPolynomial.C (t s))
end B
variable {l : ℕ} [Fact l.Prime] {C : Type} [NormedField C]
def Cy.N (E : Cy l C) (m i : ℕ) (j : Fin 2) : BivariatePolynomial C := NewtonBasisPolynomial (fun s => E.ε m ^ s) i j
end PadicSections.G.CyclotomicNodeFunctions

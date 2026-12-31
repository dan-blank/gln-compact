import AbcConjecture.NumberFields.AllDegrees.BinaryForms
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorExpansion

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree

abbrev Letter (r : ℕ) : Type := FormLetter r

abbrev depOne (r m : ℕ) : Letter r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def relPointOne (ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)) : Pt p (Fin 5) (O K (depOne r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* O K (depOne r m))) (uni p (depOne r m) K) (ρ j)

def relIdealOne (k : ℕ) (ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)) : Submodule K (O K (depOne r m)) :=
  null₀ p K (m + 1) k (relPointOne p K r m ρ)

end

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra

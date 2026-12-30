import AbcConjecture.NumberFields.AllDegrees.BinaryForms
import AbcConjecture.NumberFields.BinaryForm.ConstantsStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Form
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

def letterEmb (r : ℕ) : BinaryForm.Letter r → FormLetter r :=
  Sum.elim (fun i => Sum.inl ((5 : Fin 10).succAbove i)) Sum.inr

def formExp (q s l m κ : ℕ) : ℕ → ℕ
  | 0 => leadExp s l m
  | _ + 1 => stageExp 1 q s l m κ 1

def rootForm {R : Type} [CommRing R] {q : ℕ} (g₀ : R) (θ : Fin q → R) : MvPolynomial (Fin 2) R :=
  C g₀ * ∏ v, (X 1 - C (θ v) * X 0)

end AbcNumberFields.DegreeFree.Form

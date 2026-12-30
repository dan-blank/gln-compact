module
public import AbcConjecture.NumberFields.Foundations.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Polarised
open Module MvPolynomial
variable {F : Type} [Field F] {M : ℕ}

def lift (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Fin (M + 1) → F) : Fin (M + 1) → F :=
  fun l => eval x (f l)
end AbcNumberFields.Polarised

module
public import AbcConjecture.NumberFields.Vojta.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Preperiodic
open NumberField Height IsDedekindDomain Real Module MvPolynomial
variable {F : Type} [Field F]

structure RatMap (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0

variable [NumberField F] {k : ℕ}
end AbcNumberFields.Preperiodic

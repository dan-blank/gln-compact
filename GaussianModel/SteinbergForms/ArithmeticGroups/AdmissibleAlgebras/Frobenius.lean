import GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.InertPrimes
import Mathlib.FieldTheory.Galois.Abelian

noncomputable section
namespace SteinbergForms.Hasse
open NumberField IsDedekindDomain Ideal
open GaussianFoundations.Ideles hiding ord
open scoped Pointwise IsMulCommutative
set_option linter.unusedSectionVars false

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {p q n : ℕ} {σ : Gal(E/F)}

variable [prime : Fact p.Prime]

variable (F p n) in
structure InertField where
  M : Type
  [field : Field M]
  [numberField : NumberField M]
  [abelian : IsAbelianGalois ℚ M]
  [algebra : Algebra F M]
  frob : Gal(M/F)
  generates : Generates frob n
  isFrobenius : IsFrobenius p frob

attribute [instance] InertField.field InertField.algebra InertField.numberField InertField.abelian

instance [IsTotallyComplex F] (I : InertField F p n) : IsCMField I.M := have := isTotallyComplex_of_algebra F I.M; inferInstance

end SteinbergForms.Hasse

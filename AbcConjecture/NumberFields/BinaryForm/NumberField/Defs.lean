import AbcConjecture.NumberFields.BinaryForm.Defs
import AbcConjecture.NumberFields.FieldSide.Statements

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.BinaryForm
open MvPolynomial NumberField AbcNumberFields.UniformInequality AbcNumberFields.F
open AbcFoundations.WittJets.PrimeClasses (ex)

structure ShearedPointData (F : Type) [Field F] [NumberField F] (r : ℕ) where
  num : 𝓞 F
  den : 𝓞 F
  shift : ℕ
  zeta : 𝓞 F
  beta : 𝓞 F
  nearConst : ℤ
  part : Fin (r ^ 2 + 1) → 𝓞 F
  splitConst : ℤ
  rest : 𝓞 F
  bezoutA : 𝓞 F
  bezoutB : 𝓞 F
  bezoutValue : ℤ
  discConst : 𝓞 F
  discU : Polynomial (𝓞 F)
  discW : Polynomial (𝓞 F)

end AbcNumberFields.BinaryForm

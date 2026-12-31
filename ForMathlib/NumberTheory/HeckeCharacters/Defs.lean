import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MellinTransform
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import ForMathlib.NumberTheory.HeckeCharacters.TotallyPositive.Defs

open scoped Matrix NumberField
open NumberField

noncomputable section

namespace Science.HeckeCharacters

section Hecke

variable {K : Type*} [Field K]

variable [NumberField K]

variable (K) in
def idealsUpTo (X : ℝ) : Finset (Ideal (𝓞 K)) := by
  classical exact (Ideal.finite_setOfPred_absNorm_le ⌊X⌋₊).toFinset.erase ⊥

end Hecke

end Science.HeckeCharacters

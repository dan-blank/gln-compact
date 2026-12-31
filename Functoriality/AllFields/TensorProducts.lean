import Functoriality.AdmissibleClasses.TensorProducts.Descent
import Functoriality.AdmissibleClasses.TensorProducts.SplitPlaces
import Functoriality.AdmissibleClasses.TensorProducts.StrongMultiplicityOne
import Functoriality.AdmissibleClasses.IteratedClass.ClosureProperties
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FunctorialityAllFields.P
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction AdmissibleClasses AdmissibleClasses.T
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
section
open SolubleTowers (fQ HasTensorProducts IsTensorAt PrimeCyclicTowerLe)
open SolubleTowers SolubleTowers.N SolubleTowers.DeepCharacterCliffordTheory SolubleTowers.TwoCharacterSums
variable {F k K M N N' : Fld} [NumberField F] [NumberField k] [NumberField K] [NumberField M] {P : Ideal Zb} {Θ Θ' V V' : PrimeIndexedFunctionSystem} {m m' : ℕ}
  {χ ψ : Gal K →* ℂˣ} {a b g u : G}
structure FieldTowerData (F k K M : Fld) [NumberField F] [NumberField k] [NumberField K] [NumberField M] : Prop where
  h : F ≤ k
  h' : k ≤ K
  hM : K ≤ M
  gl : GalOver k M
  levelParameter₂ : HasTensorProducts h
  t3k : ∀ X Z B : Isob k, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B → wS B = wS X * wS Z
  a : Q.Tr k K
  b : Q.Tr K M
  d : Q.Tr k M
end
end FunctorialityAllFields.P

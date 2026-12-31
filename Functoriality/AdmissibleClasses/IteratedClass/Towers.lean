import Functoriality.AdmissibleClasses.IteratedClass.SolubleExtensions
import Functoriality.AdmissibleClasses.ExactLifts.Statement
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleClasses.Q
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
open SolubleTowers (fQ HasTensorProducts TPw IsTensorAt PrimeCyclicTowerLe HasFiniteLevel₅ MatchesAlmostEverywhere₂ Sol)
open SolubleTowers.N (wS IsExactInduction IsExactBaseChange₂ IsExactTensor AIx BCx TPx)
inductive CyclicAlternatingTower : Fld → Fld → Prop
  | refl (k : Fld) : CyclicAlternatingTower k k
  | cyc (k k' k'' : Fld) [NumberField k'] [NumberField k''] (d : ℕ) (s σ η) (C : CycExt k' k'' d s σ η) :
      CyclicAlternatingTower k k' → d.Prime → CyclicAlternatingTower k k''
  | alt (k k' K L : Fld) [NumberField k'] [NumberField K] [NumberField L] (X : E.A5 k' K L) : CyclicAlternatingTower k k' → CyclicAlternatingTower k L
def Tr (k K : Fld) [NumberField k] [NumberField K] : Prop := AIx k K ∧ BCx k K
end AdmissibleClasses.Q

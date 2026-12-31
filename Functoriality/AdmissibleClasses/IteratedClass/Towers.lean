import Functoriality.AdmissibleClasses.IteratedClass.SolubleExtensions
import Functoriality.AdmissibleClasses.ExactLifts.Statement
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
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
theorem CyclicAlternatingTower.trans {k K M : Fld} (a : CyclicAlternatingTower k K) (b : CyclicAlternatingTower K M) : CyclicAlternatingTower k M := by
  induction b with
  | refl => exact a
  | cyc k' k'' d s σ η C t hd ih => exact .cyc k k' k'' d s σ η C ih hd
  | alt k' K L X t ih => exact .alt k k' K L X ih
section
variable {k K M : Fld} [NumberField k] [NumberField K] [NumberField M]
theorem Tr.trans (a : k ≤ K) (b : K ≤ M) (x : Tr k K) (y : Tr K M) : Tr k M := by
  refine ⟨fun B u => ?_, fun A u => ?_⟩
  · obtain ⟨B₁, u₁, e₁⟩ := y.1 B u
    obtain ⟨B₂, u₂, e₂⟩ := x.1 B₁ u₁
    refine ⟨B₂, u₂, ?_⟩
    rw [e₂, e₁]
    exact ((SolubleTowers.N.syA k K a (rank B) 0 (wS B) 0).2.2.2 M b).1 (SolubleTowers.M.ws M B B).1
  · obtain ⟨A₁, u₁, e₁⟩ := x.2 A u
    obtain ⟨A₂, u₂, e₂⟩ := y.2 A₁ u₁
    refine ⟨A₂, u₂, ?_⟩
    rw [e₂, e₁]
    exact ((SolubleTowers.N.syA k K a 0 0 (wS A) 0).2.2.2 M b).2
end
end AdmissibleClasses.Q

module

public import AbcConjecture.Foundations.JetTheory.LiftLabels
import AbcConjecture.Foundations.JetTheory.LiftByCutting.Splitting
import AbcConjecture.Foundations.WittJets.ExactJets.ChangeOfWeight

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j} [W.IsDense]

theorem InvMember.exists_cut_lift (O : InvMember D η l G) (h : Par p η l) (hG : Good D η l j G) {S : Set ℝ} (hS : MeasurableSet S)
    (hA : win η l ⊆ S) {x : UniformVariablePoint W (j + 1)} (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) :
    ∃ q, O.Lift (WindowUpperEndNNReal η l) (psi η l) q ∧ ∀ E₁ E₂, Unif (pair E₁ E₂) →
      cut W (theta η l) (hR p (NodesZeroTwoThree p) (lab x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        lab q (fun E => WindowUpperEndNNReal η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  intros; apply _root_.AbcFoundations.WittJets.cut_foreign_weight <;> assumption

end AbcFoundations.JetTheory

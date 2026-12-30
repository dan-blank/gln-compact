import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.LeafStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.LeafOrdersIntegerReduction

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace StandardLeavesOf
variable {p : ℕ} [Fact p.Prime]

theorem isFrame_pairRow [NeZero p] (y : Witt p) : IsFrame (pairRow y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [pairRow] at this

end StandardLeavesOf

end AbcNumberFields.DegreeFree.Continued

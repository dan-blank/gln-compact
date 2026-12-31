import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.Assembly

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem P_sum {κ : Type*} (s : Finset κ) (a : κ → ℝ) :
    ∏ l ∈ s, P p (a l) = P p (∑ l ∈ s, a l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P_zero]
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, P_add]

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W

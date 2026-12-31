import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statements.IntermediateStatements

namespace AbsoluteGrothendieck.SecondMomentModules.T1
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def locallyConstantFactorsThroughCosets : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (f : LocallyConstant F ℂ_[p]),
    ∃ N : Subgroup F, IsOpen (N : Set F) ∧ N.Normal ∧ ∀ x y, x⁻¹ * y ∈ N → f x = f y

end
end AbsoluteGrothendieck.SecondMomentModules.T1

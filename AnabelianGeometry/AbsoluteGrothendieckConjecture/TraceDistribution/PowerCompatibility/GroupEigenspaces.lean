import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.LargerPowers

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem normalCore_isOpen_normal_le {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    IsOpen (V.normalCore : Set F) ∧ V.normalCore.Normal ∧ V.normalCore ≤ V := by
  haveI : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (V.normalCore_isClosed (Subgroup.isClosed_of_isOpen V hV)), V.normalCore_normal,
    V.normalCore_le⟩

end
end AbsoluteGrothendieck.SecondMomentModules

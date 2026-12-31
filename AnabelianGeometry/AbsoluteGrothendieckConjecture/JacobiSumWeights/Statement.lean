import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs

namespace AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def secondDerivedClosure (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] : Subgroup F :=
  (derivedSeries F 2).topologicalClosure

instance w20_F2_normal (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] :
    (secondDerivedClosure F).Normal := by
  have := derivedSeries_normal F 2
  exact Subgroup.is_normal_topologicalClosure _

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity

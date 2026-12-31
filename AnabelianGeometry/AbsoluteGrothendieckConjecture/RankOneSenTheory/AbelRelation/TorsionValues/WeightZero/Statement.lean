import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.CoboundaryVanishing

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def padicLogLimit (x : ℂ_[p]) : ℂ_[p] :=
  limUnder atTop fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (x ^ (p ^ k) - 1)

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

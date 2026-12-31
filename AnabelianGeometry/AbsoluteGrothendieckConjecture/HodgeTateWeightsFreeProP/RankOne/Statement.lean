import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.PadicLogarithm.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev padicIntToPadicComplex (a : ℤ_[p]) : ℂ_[p] := (rankOneBaseCp p).ι a

abbrev padicLogPadicComplex (u : ℂ_[p]) : ℂ_[p] := padicLogSeries p u

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights

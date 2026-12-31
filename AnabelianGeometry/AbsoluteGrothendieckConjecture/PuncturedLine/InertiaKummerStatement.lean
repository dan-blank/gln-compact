import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement02

namespace AbsoluteGrothendieck.PuncturedLineInertia
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ProPPadicPowers : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (y : F), ProP p F →
    ∃ e : Multiplicative ℤ_[p] →* F, Continuous e ∧ e (Multiplicative.ofAdd 1) = y
end
end AbsoluteGrothendieck.PuncturedLineInertia

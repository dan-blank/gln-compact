import AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.DualityStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cusps.FreeBasis
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.GaloisStability
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.MagnusExpansion.Density

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.JetDuality₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isFreeProPBasis_of_markSys_one_cusp {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g n : ℕ} {α β : Fin g → F}
    {x : Fin n → F} (hn : n = 1) (hM : MarkSys p α β x) :
    IsFreeProPBasis p ⊤ (g * 2) (surfaceBasisTop (gn α β)) ∧ ∃ i : Fin n, rel α β ![x i] = 1 := by
  subst hn
  refine ⟨?_, 0, ?_⟩
  · have e : bs (m := 0) α β x = surfaceBasisTop (gn α β) := funext fun i => Fin.append_left _ _ i
    rw [← e]
    exact SenBoundCusps.isFreeProPBasis_surface_generators p (m := 0) α β x hM
  · rw [show ![x 0] = x from funext fun i => by rw [Subsingleton.elim i 0]; rfl]
    exact hM.2.2.1

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.JetDuality₂

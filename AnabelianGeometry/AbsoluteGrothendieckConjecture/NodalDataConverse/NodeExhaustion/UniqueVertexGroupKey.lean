import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.VertexGroupConjugates

namespace AbsoluteGrothendieck.NodalDataConverse.NodeExhaustion
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Fn MulAction
noncomputable section

variable {p : ℕ} [Fact p.Prime]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n g : ℕ} {G : CuspidalGraphOfGroups F k n}
  {α β : Fin g → F} {x : Fin n → F}

def memConjFlagGroup (G : CuspidalGraphOfGroups F k n) (z : F) : Prop := ∃ (b : GraphFlag k n) (t : F), z ∈ Cyc (t * G.y b * t⁻¹)

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

end
end AbsoluteGrothendieck.NodalDataConverse.NodeExhaustion

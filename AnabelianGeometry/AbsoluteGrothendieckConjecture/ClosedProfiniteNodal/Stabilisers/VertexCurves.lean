import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.ActionOnGraph

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {π : E →* Γ}

theorem surfaceExtension_no_cusps_of_closed {g : ℕ} {α β : Fin g → π.ker} (h : IsClosedSurfaceGroupExtension₂ p π α β) : IsClosedSurfaceGroupExtension p π α β (nl π.ker) :=
  ⟨h.1, h.2.1, h.2.2.1, rfl, by have := h.2.2.2.1; omega, h.2.2.2.2⟩

theorem nodal_of_leglessNodalConclusion {k g : ℕ} {G : CuspidalGraphOfGroups π.ker k 0} (h : LeglessNodalConclusion p π g G) : Nod p π (nl π.ker) g G :=
  ⟨h.2.1, h.2.2.1, ⟨h.2.2.2.1, h.1⟩, h.2.2.2.2⟩
end

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem

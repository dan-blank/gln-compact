import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.VertexGroups

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ba
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (stabiliserImage_eq_proPResidual_iff Nq_eq_Op_of_Up isClosed_proPResidual₂ conj_mem_proPResidual proPResidual_le₂)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (coe_NE mem_proPResidual_iff_map_eq_one)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Ba (normaliser_le_normaliser_proPResidual)
end AbsoluteGrothendieck.ClosedGroupLevels.Ba
namespace AbsoluteGrothendieck.ClosedGroupLevels.Fd
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Fd (centraliserModProPResidual_le_normaliser fd_nz_closed)
end AbsoluteGrothendieck.ClosedGroupLevels.Fd
namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (F1 G cb cu ed g1 i1)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (k mk n1 pre q tb vt y α1 β1)
end AbsoluteGrothendieck.ClosedGroupLevels.Lv

namespace AbsoluteGrothendieck.ClosedGroupLevels.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ClosedGroupLevels.Ba

variable {p : ℕ} [Fact p.Prime]

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N : Subgroup π.ker}

theorem fd_flag [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (h1 : LevelNodeIffTree p) (hp : p ≠ 2) {g : ℕ}
    {α β : Fin g → π.ker} (H : IsClosedSurfaceWeightExtension p π α β x) (hN : IsOpen (N : Set π.ker)) {V : Subgroup π.ker}
    (hV : V ∈ LevelVertices₂ π x N) : ∃ Y ∈ LevelFlags₂ π x N, Y ≤ V := by
  obtain ⟨C, hC, h⟩ := (h1 hp Γ E π g n α β x H N hN).2.2.2.1 V hV
  exact ⟨C, Or.inl hC, h⟩

end
end AbsoluteGrothendieck.ClosedGroupLevels.Fd

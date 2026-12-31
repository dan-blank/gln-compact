import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CurveIsomorphisms.CurveGroupDescriptions

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsQuotW IsQuotE)

open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
open AbsoluteGrothendieck.MarkedGraphOfGroups (as_inc_cont as_inc_val as_res as_res_val as_prj as_NE_tr)
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n}

theorem compactSpace_vertexGroup₃ (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G) (v : Fin (G.r + 1)) : CompactSpace (G.D v) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  exact isCompact_iff_compactSpace.1 (hG.1.1 v).1.isCompact

theorem vertex_curve_holds₃ : Crv_Cut p := by
  intro hS hp Γ E _ _ _ _ _ _ π g n α β x k G ε hH hG hε
  have key : ∀ v : Fin (G.r + 1), ∃ (C : Cv p (G.D v) (VertexStabiliser₂ G v) (FlagAtVertex G v)) (h : ProfiniteInt₂ˣ),
      IsMaximalUnramifiedTower C ε (inc G v) (prj π (VertexStabiliser₂ G v)) (yAt G v) h (G.gv v) := fun v => by
    have := compactSpace_vertexGroup₃ hH hG v
    exact exists_maximalUnramifiedTower_of_quotient (pr := ProfiniteNodalTheorem.prV G v) (G.ev v) (hG.2.2.2.2.2.2.2.2.2 v)
      (fun _ => rfl) hε
  choose C h hC using key
  exact ⟨C, h, hC⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem

import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.VertexCurve
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.FlagNormalisers

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n}

theorem compactSpace_vertexGroup_nodal (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G) (v : Fin (G.r + 1)) : CompactSpace (G.D v) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  exact isCompact_iff_compactSpace.1 (hG.1.1 v).1.isCompact

theorem compactSpace_vertexStabiliser_nodal (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (v : Fin (G.r + 1)) : CompactSpace (VertexStabiliser₂ G v) :=
  isCompact_iff_compactSpace.1 ((hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.1 v).1.isCompact

theorem cvA_vertexStabiliser_nodal (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (v : Fin (G.r + 1)) : IsAffineHyperbolicExtension (inc G v) (prj π (VertexStabiliser₂ G v)) (yAt G v) (G.gv v) := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  obtain ⟨-, hnv, -, hop, -, -, hv, -⟩ := hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG
  obtain ⟨-, h1, h2⟩ := hv v
  obtain ⟨hcl, h3, hM, hz⟩ := hG.1.1 v
  refine ⟨as_inc_cont v, fun a b h => Subtype.ext (Subtype.ext (congrArg (fun t : VertexStabiliser₂ G v => (t : E)) h)),
    continuous_subtype_val.comp (hH.2.1.comp continuous_subtype_val), ?_, ?_,
    _, _, _, _, G.ev v, hnv v, h3, hM, fun j => ?_⟩
  · have e1 : ((prj π (VertexStabiliser₂ G v)).range : Set (padicAbsGaloisGroup p)) = Subtype.val '' ((E1 G).map π : Set Γ) := by
      rw [← h1]
      ext s
      exact ⟨fun ⟨a, ha⟩ => ⟨_, ⟨a, a.2, rfl⟩, ha⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
    rw [e1]
    refine hH.1.isOpenMap_subtype_val _ ?_
    have : (E1 G).FiniteIndex := by
      have := Subgroup.quotient_finite_of_isOpen _ hop
      exact Subgroup.finiteIndex_of_finite_quotient
    have : ((E1 G).map π).FiniteIndex :=
      ⟨fun h => Subgroup.FiniteIndex.index_ne_zero (H := E1 G)
        (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_map_dvd _ hH.2.2.1))⟩
    refine Subgroup.isOpen_of_isClosed_of_finiteIndex (G := Γ) ((E1 G).map π) ?_
    rw [Subgroup.coe_map]
    exact ((Subgroup.isClosed_of_isOpen _ hop).isCompact.image hH.2.1).isClosed
  · ext a
    constructor
    · rintro ⟨d, rfl⟩
      exact congrArg Subtype.val (d.1.2 : π _ = 1)
    · intro ha
      have h3 : (a : E) ∈ VertexStabiliser₂ G v ⊓ π.ker := ⟨a.2, Subtype.ext ha⟩
      rw [h2] at h3
      obtain ⟨d, hd, e1⟩ := h3
      exact ⟨⟨d, hd⟩, Subtype.ext e1⟩
  · exact conjProcyclic_apply_of_procyclic_eq hz j

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem

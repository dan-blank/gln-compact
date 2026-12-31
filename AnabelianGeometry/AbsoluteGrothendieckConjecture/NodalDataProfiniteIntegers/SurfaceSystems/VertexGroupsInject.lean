import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.SurfaceSystems.RelationsAlongTree
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.SurfaceSystems.SystemsAndMaps
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexGroupPresentation.PrescribedCuspOrders

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (rel)
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Cmp Over)
open AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexGroupPresentation₂

theorem exists_finite_quotient_map_ne_one {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
    [TotallyDisconnectedSpace A] {d : A} (hd : d ≠ 1) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (f : A →* P), IsLocallyConstant f ∧ f d ≠ 1 := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := d)) hd.symm
  have : DiscreteTopology (A ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen'
  refine ⟨A ⧸ N.toSubgroup, inferInstance, N.toSubgroup.quotient_finite_of_isOpen N.isOpen', QuotientGroup.mk' _,
    (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, fun h => ?_⟩
  exact hN ((QuotientGroup.eq_one_iff d).1 h) rfl

end AbsoluteGrothendieck.NodalCurveGraphOfGroups

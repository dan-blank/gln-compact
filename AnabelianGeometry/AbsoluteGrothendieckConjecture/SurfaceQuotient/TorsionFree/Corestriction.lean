import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
variable {G : Type} [Group G] {M : Type} [AddCommGroup M]

theorem finite_quotient_subgroupOf_of_isOpen [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (V W : Subgroup G)
    (hWo : IsOpen (W : Set G)) : Finite (V ⧸ W.subgroupOf V) := by
  have : Finite (G ⧸ W) := Subgroup.quotient_finite_of_isOpen W hWo
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.finite_quotient_of_finiteIndex

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover

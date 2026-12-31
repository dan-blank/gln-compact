import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.QuotientGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.GeneratorAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.InertiaElements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineClasses.RationalFunctionGaloisGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Main

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] {m : ℕ} {y : Fin (m + 2) → K} {ε : ℕ+ → Ω}
  {O : Fin (m + 2) → ValuationSubring Ω} {ν : Fin (m + 2) → (Ω ≃ₐ[RatFunc K] Ω)} {OI : ValuationSubring Ω}
  {νI : Ω ≃ₐ[RatFunc K] Ω}

omit [Field K] [CharZero K] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
  [IsAlgClosure (RatFunc K) Ω] in
theorem on_sub {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (π : G →* H) (hπ : Continuous π) (g : G) : π '' (ClosedCyclicSubgroup₂ g : Set G) ⊆ ClosedCyclicSubgroup₂ (π g) := by
  simp only [ClosedCyclicSubgroup₂, Subgroup.topologicalClosure_coe]
  rw [← MonoidHom.map_zpowers, Subgroup.coe_map]
  exact image_closure_subset_closure_image hπ

omit [Field K] [CharZero K] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
  [IsAlgClosure (RatFunc K) Ω] in
theorem closedCyclic_map_eq_image {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (π : G →* H) (hπ : Continuous π) (g : G) :
    (ClosedCyclicSubgroup₂ (π g) : Set H) = π '' (ClosedCyclicSubgroup₂ g : Set G) := by
  refine le_antisymm ?_ (on_sub π hπ g)
  have hc : IsClosed (π '' (ClosedCyclicSubgroup₂ g : Set G)) :=
    ((Subgroup.isClosed_topologicalClosure _).isCompact.image hπ).isClosed
  simp only [ClosedCyclicSubgroup₂, Subgroup.topologicalClosure_coe] at hc ⊢
  refine closure_minimal ?_ hc
  rw [← MonoidHom.map_zpowers, Subgroup.coe_map]
  exact Set.image_mono subset_closure

theorem on_cpt : CompactSpace (Ω ≃ₐ[RatFunc K] Ω) := by
  have : CharZero (RatFunc K) := charZero_of_injective_algebraMap (algebraMap K (RatFunc K)).injective
  have := AbsoluteGrothendieck.CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ (RatFunc K) Ω
  infer_instance

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In

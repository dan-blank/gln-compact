import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.CommutingLinearMap
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Subgroup Filter Topology
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField geometricFunctionFieldInclusion)
section
variable {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable [CompactSpace G]
theorem exists_openSubgroup_of_eventually_nhds_one₂ [TotallyDisconnectedSpace G] {P : G → Prop} (h : ∀ᶠ s in 𝓝 (1 : G), P s) : ∃ U : OpenSubgroup G, ∀ s ∈ U, P s := by
  obtain ⟨O, a, o, m⟩ := mem_nhds_iff.1 h
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  exact ⟨U.toOpenSubgroup, fun s k => a (hU k)⟩
end
theorem exists_algEquiv_of_valuation_comap_eq (F : Type) {Ω : Type} [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (a : Algebra.IsAlgebraic F Ω) (V W : ValuationSubring Ω)
    (h : V.comap (algebraMap F Ω) = W.comap (algebraMap F Ω)) : ∃ g : Ω ≃ₐ[F] Ω, ∀ x, g x ∈ W ↔ x ∈ V :=
  have : IsAlgClosure F Ω := ⟨inferInstance, a⟩
  (FinitelyGeneratedFields.cj F Ω V W).1 h
end ProPGrothendieck.HyperbolicCurves

import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part08

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.FinitelyGeneratedFields
open AbsoluteGrothendieck.L0 (Qb)

theorem exists_quotient_by_ker_map_subtype {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Group Q] [TopologicalSpace Q] [T2Space Q] (H : Subgroup G)
    (hc : IsClosed (H : Set G)) (h : H →* Q) (h1 : Continuous h) (h2 : Function.Surjective h) (hN : (h.ker.map H.subtype).Normal) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : T2Space E) (j : Q →* E) (π : G →* E),
      Continuous j ∧ Function.Injective j ∧ Continuous π ∧ Function.Surjective π ∧ π.ker = h.ker.map H.subtype ∧
      ∀ x, j (h x) = π x.1 := by
  let N := h.ker.map H.subtype
  have : CompactSpace H := isCompact_iff_compactSpace.1 hc.isCompact
  have : IsClosed (N : Set G) := hc.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage h1)
  let π := QuotientGroup.mk' N
  have hπ : ∀ x, π x = 1 ↔ x ∈ N := fun x => QuotientGroup.eq_one_iff x
  have πc : Continuous π := QuotientGroup.continuous_mk
  let j : Q →* G ⧸ N := h.liftOfSurjective h2 ⟨π.comp H.subtype, fun x hx => (hπ _).2 ⟨x, hx, rfl⟩⟩
  have hj : ∀ x, j (h x) = π x.1 := fun x => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  refine ⟨G ⧸ N, inferInstance, inferInstance, inferInstance, inferInstance, j, π,
    (h1.isClosedMap.isQuotientMap h1 h2).continuous_iff.2 ?_, (injective_iff_map_eq_one _).2 fun q hq => ?_, πc,
    QuotientGroup.mk'_surjective N, QuotientGroup.ker_mk' N, hj⟩
  · rw [show j ∘ h = π ∘ Subtype.val from funext hj]
    exact πc.comp continuous_subtype_val
  · obtain ⟨x, rfl⟩ := h2 q
    obtain ⟨y, hy, e⟩ := (hπ _).1 ((hj x).symm.trans hq)
    obtain rfl : y = x := Subtype.ext e
    exact hy

end ProPGrothendieck.FreeGroupTowers

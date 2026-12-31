import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Basic
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part25

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Module Function Filter Topology
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap)
theorem isOpen_layer_stabilizer {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)} (x : IsGaloisExtensionByGroup j π) (O : OpenSubgroup P)
    (N : Subgroup E) (hN : ∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) : IsOpen (N : Set E) := by
  obtain ⟨k, ks, kc⟩ := k_act x
  obtain ⟨u, v, ou, -, su, sv, s⟩ := generalized_tube_lemma (s := {(1 : E)}) (t := (O : Set P)) isCompact_singleton O.isClosed.isCompact (O.isOpen.preimage kc) (by
    rintro ⟨e, y⟩ ⟨rfl, m⟩
    simpa using m)
  exact N.isOpen_of_mem_nhds (g := 1) (mem_of_superset (ou.mem_nhds (su rfl)) fun e m => (hN e).2 fun y => ⟨⟨_, s (Set.mk_mem_prod m (sv y.2))⟩, ks e y⟩)
end ProPGrothendieck.MotivicMarkedExtensions.T1.K

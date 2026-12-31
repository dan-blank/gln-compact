import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources

def FR' : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [TotallyDisconnectedSpace Q],
    (∀ U : Subgroup Q, IsOpen (U : Set Q) → ∃ k : ℕ, U.index = p ^ k) →
    ∀ (s : Finset Q), (Subgroup.closure (s : Set Q)).topologicalClosure = ⊤ →
    ∀ D : Subgroup Q, IsOpen (D : Set Q) →
      ∃ H ∈ nhds (1 : Q), ∀ Z : Subgroup Q, IsClosed (Z : Set Q) → Z ≤ D →
        (∀ g ∈ D, ∃ z ∈ Z, z⁻¹ * g ∈ H) → Z = D

example : FR' ↔ FrattiniOfOpenIsOpen := by
  constructor
  · intro h p _ Q _ _ _ _ _ s D hU hs hD
    obtain ⟨H, hH, h⟩ := h p Q (fun U hUo => hU ⟨U, hUo⟩) s hs D hD
    exact ⟨H, hH, fun Z hZ hc hg => (h Z hc hZ hg).ge⟩
  · intro h p _ Q _ _ _ _ _ hU s hs D hD
    obtain ⟨H, hH, h⟩ := h p Q s D (fun U => hU U.toSubgroup U.isOpen) hs hD
    exact ⟨H, hH, fun Z hc hZ hg => le_antisymm hZ (h Z hZ hc hg)⟩

end ProPGrothendieck.HigherDimensionalSources

import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

namespace PadicSections
namespace G

def FreeOfSchreierCount (l : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (d : ℕ), l.Prime → CgProL l G → 1 ≤ d →
    CgD l (⊤ : Subgroup G) d →
    (∀ H : Subgroup G, IsOpen (H : Set G) → CgD l H (H.index * (d - 1) + 1)) →
    ∀ x : Fin d → G, (∀ χ₁ χ₂ : CgChar l (⊤ : Subgroup G),
      (∀ i, χ₁.1 ⟨x i, Subgroup.mem_top _⟩ = χ₂.1 ⟨x i, Subgroup.mem_top _⟩) → χ₁ = χ₂) →
    CgFreeOn l x

def NotMemFrattiniOfNotMem (l : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G], l.Prime → CgProL l G →
    ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∀ g : G, g ∉ N →
      ∃ χ : CgChar l (N ⊔ Subgroup.zpowers g),
        χ.1 ⟨g, Subgroup.mem_sup_right (Subgroup.mem_zpowers g)⟩ ≠ 1

def OpenSubgroupsSeparateOne : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (g : G), g ≠ 1 → ∀ V : Subgroup G, IsOpen (V : Set G) →
    ∃ W : Subgroup G, IsOpen (W : Set G) ∧ W ≤ V ∧ g ∉ W

def StableOpenNormalSubgroup (l : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (d : ℕ), l.Prime → CgProL l G → CgD l (⊤ : Subgroup G) d →
    ∀ σ : G ≃* G, Continuous σ → ∀ V : Subgroup G, IsOpen (V : Set G) →
      ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ N ≤ V ∧
        N ≤ N.comap σ.toMonoidHom ∧ N ≤ N.comap σ.symm.toMonoidHom

def CgEigF (l : ℕ) {G : Type} [Group G] [TopologicalSpace G] (σ : G ≃* G) : Prop :=
  ∀ H : Subgroup G, IsOpen (H : Set G) → H ≤ H.comap σ.toMonoidHom →
    H ≤ H.comap σ.symm.toMonoidHom → ∀ h : H, σ h.1 = h.1 → ∀ χ : CgChar l H, χ.1 h = 1

end G
end PadicSections

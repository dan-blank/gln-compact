import AnabelianGeometry.Foundations.Statements.MarkedExtensions.Basic
import AnabelianGeometry.Foundations.Statements.GraphsOfMaps.TwoRoots

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

def AuxiliaryStatementFifteen : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [TotallyDisconnectedSpace H] (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (σ : Fin m ≃ ι) (x : ι → H), CgProL l H → CgFreeOn l (x ∘ σ) →
  ∃ (ab : H → ι → ℤ_[l]) (b : H → ι → ι → ℤ_[l]), Continuous ab ∧ Continuous b ∧ (∀ i, ab (x i) = Pi.single i 1) ∧
    (∀ g h : H, ab (g * h) = ab g + ab h ∧ ∀ i j, b (g * h) i j = b g i j + b h i j + ab g i * ab h j) ∧
    (∀ g : H, ab g = 0 ↔ g ∈ (commutator H).topologicalClosure) ∧ ∀ (g : H) (z : ℤ_[l]), ∃ y ∈ (Subgroup.zpowers g).topologicalClosure, ab y = z • ab g
end PuncturedLineSections
end G
end PadicSections

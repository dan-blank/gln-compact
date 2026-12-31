import AnabelianGeometry.ProPGrothendieckConjecture.Birational.FieldTowers

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup IntermediateField
def IsSubnormalUpToFiniteIndex {G : Type} [Group G] [TopologicalSpace G] : ℕ → Subgroup G → Prop
  | 0 => fun B => B = ⊤
  | n + 1 => fun B => IsClosed (B : Set G) ∧ ∃ A, B ≤ A ∧ (B.relIndex A ≠ 0 ∨ (B.subgroupOf A).Normal) ∧ IsSubnormalUpToFiniteIndex n A
end ProPGrothendieck.Birational₂

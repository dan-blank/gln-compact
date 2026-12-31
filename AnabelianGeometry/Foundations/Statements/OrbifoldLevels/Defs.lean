import AnabelianGeometry.Foundations.Statements.FreeGroups.WordCoefficients

namespace PadicSections
namespace G
namespace PuncturedLineSections

noncomputable section

structure OrbifoldLevel (H : Type) [Group H] where
  U : Subgroup H
  m : ℕ
  x : Fin m → U
  o : Fin m → ℕ
  f : H
section
variable (l : ℕ) {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
def OrbifoldLevel.G (D : OrbifoldLevel H) (i : Fin D.m) : Set H := {y | ∃ u ∈ D.U, y = u * (D.x i : H) * u⁻¹}
def OrbifoldLevel.K (D : OrbifoldLevel H) : Subgroup H := (Subgroup.closure {y | ∃ i, D.o i ≠ 0 ∧ y ∈ D.G i}).topologicalClosure
def OrbifoldLevel.Fr (D : OrbifoldLevel H) : Prop := IsClosed (D.U : Set H) ∧ Dense ((Subgroup.closure (Set.range D.x) : Subgroup D.U) : Set D.U) ∧ (∀ i, D.x i ^ D.o i = 1) ∧
  ∀ (P : Type) [Group P] [Finite P], IsPGroup l P → ∀ g : Fin D.m → P, (∀ i, g i ^ D.o i = 1) → ∃ φ : D.U →* P, IsOpen (φ.ker : Set D.U) ∧ ∀ i, φ (D.x i) = g i
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] (β : Γ →* MulAut H) (c : Γ → H)
end
end

end PuncturedLineSections
end G
end PadicSections

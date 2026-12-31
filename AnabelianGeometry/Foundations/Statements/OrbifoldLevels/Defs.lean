import AnabelianGeometry.Foundations.Statements.FreeGroups.NonconstantTripod
import AnabelianGeometry.Foundations.Statements.MarkedExtensions.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.ProLQuotient.AdmissibleSubgroups
import AnabelianGeometry.Foundations.Statements.Places.Basic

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
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] (β : Γ →* MulAut H) (c : Γ → H)
end
end

end PuncturedLineSections
end G
end PadicSections

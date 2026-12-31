import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.CompletedAlgebra

noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal FrattiniFrame Matrix

def sg {g : ℕ} (a : J g) : ℤ := if a.2 then 1 else -1
def fl {g : ℕ} {i₀ : Fin g} (a : I0 i₀) : I0 i₀ := ⟨(a.1.1, !a.1.2), a.2⟩
variable {l g : ℕ} [Fact l.Prime] {A : Type} [Ring A] [Algebra (Kb l) A] {i₀ : Fin g}
def lin (U : CompletedSurfaceGroupAlgebra l g A) (y : T0 l g) : A := ∑ b, algebraMap ℤ_[l] (Kb l) (y b) • U.xi b
variable {F E : Type} [Group F] [TopologicalSpace F] [Group E]
end OuterAction₂
end G
end PadicSections

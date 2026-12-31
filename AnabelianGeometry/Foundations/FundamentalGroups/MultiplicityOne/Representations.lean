import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

noncomputable section

namespace PadicSections
namespace G
namespace MultiplicityOne₂

open Matrix

variable (l : ℕ) [Fact l.Prime]

structure CongruenceRepresentation {E : Type} [Group E] [TopologicalSpace E] (H : Subgroup E) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  ρ : E →* Matrix ι ι ℤ_[l]
  a : Matrix ι ι ℤ_[l]
  cont : Continuous ρ
  one : ∀ h ∈ H, ∃ M, ρ h = 1 + (l : ℤ_[l]) ^ 2 • M
  comm : ∀ e, a * ρ e = ρ e * a

attribute [instance] CongruenceRepresentation.fin CongruenceRepresentation.dec

def TT {E : Type} [Group E] [TopologicalSpace E] (H : Subgroup E) : Set (E → ℤ_[l]) :=
  {f | ∃ R : CongruenceRepresentation l H, ∀ e, f e = trace (R.a * R.ρ e)}

variable {l}

def IsTopologicallyFG₃ (F : Type) [Group F] [TopologicalSpace F] : Prop :=
  ∃ s : Finset F, Dense ((Subgroup.closure (s : Set F) : Subgroup F) : Set F)

end MultiplicityOne₂
end G
end PadicSections

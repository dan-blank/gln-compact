import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame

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

variable {l}

end MultiplicityOne₂
end G
end PadicSections

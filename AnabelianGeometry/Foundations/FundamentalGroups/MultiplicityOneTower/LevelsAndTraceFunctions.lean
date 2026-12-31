import Mathlib
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Representations

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace MultiplicityOne₂
open B
variable {l : ℕ} [Fact l.Prime] {I : Type} {C : I → Cv l} {n : ℕ} {Qm : Type} [Group Qm]

structure FramedCuspidalLevel (C : I → Cv l) (n : ℕ) (Qm : Type) [Group Qm] (G : Type) [Group G] [TopologicalSpace G] where
  E : Type
  [gE : Group E] [tE : TopologicalSpace E] [tgE : IsTopologicalGroup E] [cE : CompactSpace E] [hE : T2Space E]
  [dE : TotallyDisconnectedSpace E]
  π : E →* G
  cont : Continuous π
  onto : Function.Surjective π
  c : Fin n → π.ker
  nu : π.ker →* Qm
  keeps : GenusZeroNumberField.Keeps π c
  inn : ∀ e : E, ∃ q : Qm, ∀ x, nu (MulAut.conjNormal e x) = q * nu x * q⁻¹
  pl : ∀ e : E, ∃ a : ℕ, ∀ x : π.ker, x⁻¹ * MulAut.conjNormal (e ^ l ^ a) x ∈ FrattiniFrame.frattiniSeries₂ π.ker l 1
  dense : Dense {g | ∃ i S lab Q al ph e, π e = g ∧ FrobeniusMarkingWitness π c (C i) S lab Q al ph e}
attribute [instance] FramedCuspidalLevel.gE FramedCuspidalLevel.tE FramedCuspidalLevel.tgE FramedCuspidalLevel.cE FramedCuspidalLevel.hE FramedCuspidalLevel.dE

variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

end MultiplicityOne₂
open MultiplicityOne₂

end G
end PadicSections

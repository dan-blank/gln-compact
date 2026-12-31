import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.LevelsAndTraceFunctions

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B MultiplicityOne₂ FrattiniFrame

def LevelStepAt (n : ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (V : FramedCuspidalLevel C n Qm G), ∃ V₁ : FramedCuspidalLevel C (n + 1) Qm V.E, IsNextLevel V V₁

end G
end PadicSections

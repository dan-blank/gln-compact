import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.MatchingDefs
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.ConjugatePlaceStabilizer
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace CuspGeneratorNontrivial
open B HR MultiplicityOne₂ Fin1

variable {l n : ℕ} {G E : Type} [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem towHyp (C : Cv l) (hl : l.Prime) (S : Set (HPlace C.k C.L)) (hS : twHypS S) :
    twTowHyp C.k C.L C.A l S :=
  ⟨C.hyp.1, C.hyp.2.2.1, C.hyp.2.2.2.2.1, C.hyp.2.2.2.2.2.1, C.hyp.2.2.2.2.2.2, hl, C.hyp.2.2.2.1, hS⟩

end CuspGeneratorNontrivial
end G
end PadicSections

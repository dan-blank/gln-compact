import AnabelianGeometry.Foundations.Statements.SectionsOfLine.TowerAction
import AnabelianGeometry.Foundations.Statements.FreeGroups.InjectiveDerivation

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

noncomputable section

def ForallPrimeTopologicalGroup (P : ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H], Prop) : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H], CgProL l H → P l H
end

end PuncturedLineSections
end G
end PadicSections

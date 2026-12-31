import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.GroupData
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.TraceFormulaWeight

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace MultiplicityOne₂
open B FrattiniFrame

def TowerGroupProLAnyCusps : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)), twHypS S → CgProL l (towerGaloisGroup₂ C.k C.L C.A l S) ∧ IsTopologicallyFG₃ (towerGaloisGroup₂ C.k C.L C.A l S) ∧
    (∀ m, IsOpen (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ C.k C.L C.A l S) l m : Set (towerGaloisGroup₂ C.k C.L C.A l S))) ∧ (⨅ m, FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ C.k C.L C.A l S) l m) = ⊥ ∧
    ∀ z : towerGaloisGroup₂ C.k C.L C.A l S, (∀ y, z * y = y * z) → z = 1

end MultiplicityOne₂
end G
end PadicSections

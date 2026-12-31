import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.StatementsAtCuspNumber
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.DescentStatements
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main

noncomputable section
namespace PadicSections
namespace G
namespace CuspGroupMalnormal
open B MultiplicityOne₂

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def mv (σ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) : towerPlace k L A l S :=
  ⟨W.1.comap (σ.symm : twT k L A l S →+* twT k L A l S), by
    refine ⟨fun h => W.2.1 ?_, fun c => ?_⟩
    · ext a
      simp only [ValuationSubring.mem_top, iff_true]
      have : σ a ∈ W.1.comap (σ.symm : twT k L A l S →+* twT k L A l S) := by rw [h]; trivial
      rw [ValuationSubring.mem_comap] at this
      simpa using this
    · rw [ValuationSubring.mem_comap]
      have := W.2.2 c
      simpa [AlgEquiv.commutes] using this⟩

end CuspGroupMalnormal
end G
end PadicSections

import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.UnadjustedReductionSteps

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def TowerPlaceSmul {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) : towerPlace k L A l S :=
  ⟨W.1.comap g.symm.toRingEquiv.toRingHom, by
    intro h
    apply W.2.1
    ext a
    simp only [ValuationSubring.mem_top, iff_true]
    have : g a ∈ W.1.comap g.symm.toRingEquiv.toRingHom := by rw [h]; trivial
    simpa using this, fun c => by
    change g.symm (algebraMap L _ (algebraMap k L c)) ∈ W.1
    rw [AlgEquiv.commutes]
    exact W.2.2 c⟩

end G
end PadicSections

import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Main

noncomputable section

namespace PadicSections
namespace G
namespace PlaceStabilizerConjugation

open B

theorem over_iff {k L T : Type} [Field k] [Field L] [Algebra k L] [Field T] [Algebra L T]
    (V : HPlace k L) (W : ValuationSubring T) :
    twOverSet k L {V} T W ↔ W.comap (algebraMap L T) = V.1 := by
  constructor
  · rintro ⟨V', hV', h⟩
    rw [Set.mem_singleton_iff] at hV'
    subst hV'; exact h
  · intro h; exact ⟨V, rfl, h⟩

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def cj (ph : twT k L A l S ≃+* twT k L A l S)
    (hs : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y) (τ : towerGaloisGroup₂ k L A l S) :
    towerGaloisGroup₂ k L A l S :=
  AlgEquiv.ofRingEquiv (f := (ph.symm.trans τ.toRingEquiv).trans ph) (fun x => by
    obtain ⟨y, hy⟩ := hs x
    show ph (τ (ph.symm (algebraMap L _ x))) = algebraMap L _ x
    rw [hy, τ.commutes, ← hy, ph.apply_symm_apply])

end PlaceStabilizerConjugation
end G
end PadicSections

import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section PhDe

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def deckConj₂ (ψ : twT k L A l S ≃+* twT k L A l S)
    (h : ∀ x : L, ∃ y : L, ψ.symm (algebraMap L _ x) = algebraMap L _ y) (σ : towerGaloisGroup₂ k L A l S) :
    towerGaloisGroup₂ k L A l S :=
  AlgEquiv.ofRingEquiv (f := ψ.symm.trans (σ.toRingEquiv.trans ψ)) (fun x => by
    obtain ⟨y, hy⟩ := h x
    show ψ (σ (ψ.symm (algebraMap L _ x))) = algebraMap L _ x
    rw [hy, AlgEquiv.commutes, ← hy, RingEquiv.apply_symm_apply])

theorem deckConj₂_conj (ψ : twT k L A l S ≃+* twT k L A l S)
    (h : ∀ x : L, ∃ y : L, ψ.symm (algebraMap L _ x) = algebraMap L _ y) (σ : towerGaloisGroup₂ k L A l S) :
    twIsConj ψ σ (deckConj₂ ψ h σ) := fun _ => rfl

end PhDe

end HR
end G
end PadicSections

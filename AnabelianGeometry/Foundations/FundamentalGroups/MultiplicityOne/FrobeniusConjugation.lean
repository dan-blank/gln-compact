import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.FrobeniusPowers

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace FrobeniusTranslateConjugation
open B FrattiniFrame MultiplicityOne₂ TowerPeriodicPlaces

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)} {E : Type} [Group E] {F : Subgroup E}

theorem conj_pow {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hph : twFrob Q ph)
    (al : towerGaloisGroup₂ k L A l S → F) (e : E)
    (hc : ∀ σ σ', twIsConj ph σ σ' → ((al σ' : F) : E) = e * (al σ : E) * e⁻¹) :
    ∀ (s : ℕ) (σ σ' : towerGaloisGroup₂ k L A l S), twIsConj ((ph : RingAut (twT k L A l S)) ^ s) σ σ' →
      ((al σ' : F) : E) = e ^ s * (al σ : E) * (e ^ s)⁻¹ := by
  obtain ⟨α, -, -, hs⟩ := twistedFrobeniusConjBicontinuous_holds k L A l S Q ph hph
  intro s
  induction s with
  | zero =>
    intro σ σ' h
    have : σ' = σ := AlgEquiv.ext fun x => h x
    subst this
    simp
  | succ s ih =>
    intro σ σ' h
    have h' : twIsConj ((ph : RingAut (twT k L A l S)) ^ s) (α σ) σ' := by
      intro x
      rw [h x, hs σ, pow_succ]
      rfl
    rw [ih (α σ) σ' h', hc σ (α σ) (hs σ), pow_succ]
    group

end FrobeniusTranslateConjugation
end G
end PadicSections

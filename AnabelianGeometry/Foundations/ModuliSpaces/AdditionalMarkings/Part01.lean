import AnabelianGeometry.Foundations.ModuliSpaces.AdditionalMarkings.Defs
import AnabelianGeometry.Foundations.ModuliSpaces.FrobeniusMatching.PlaceAbove

namespace PadicSections
namespace G
namespace AdditionalMarkingTuples
open B HR LabelledCurveModuli
noncomputable section
section
variable {k k' : Type} [Field k] [Field k'] {n : ℕ} (l : ℕ) (X : Cu k n) (X' : Cu k' n)
def Dt (g c Q : ℕ) (φ : X.A ≃+* X.A) : Prop := ∃ (ψ : X.T l ≃+* X.T l) (lam : X.TowerGroup₂ l →* Multiplicative (Fin (2 * g) → ZMod (l ^ c)))
    (M : Matrix (Fin (2 * g)) (Fin (2 * g)) (ZMod (l ^ c))), IsTowerLift₂ l X φ ψ ∧ Function.Surjective lam ∧
    (∀ σ, lam σ = 1 ↔ ∀ χ : X.TowerGroup₂ l →* Multiplicative (ZMod (l ^ c)), IsOpen (χ.ker : Set (X.TowerGroup₂ l)) →
      (∀ W : towerPlace k X.L X.A l (Set.range X.S), twOverSet k X.L (Set.range X.S) _ W.1 → twStab W ≤ χ.ker) → χ σ = 1) ∧
    (∀ σ σ', twIsConj ψ σ σ' → (lam σ').toAdd = M.mulVec (lam σ).toAdd) ∧ M.det ^ 2 = (Q : ZMod (l ^ c)) ^ (2 * g)
def Tb : Prop := ∀ (F E : Type) [Field F] [Field E] [IsAlgClosed F] [IsAlgClosed E] (J : F →+* E) (a : E),
  {b | ∃ σ : E ≃+* E, (∀ c, σ (J c) = J c) ∧ σ a = b}.Finite → a ∈ Set.range J
end
end
end AdditionalMarkingTuples
end G
end PadicSections

import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTransfer.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.NormPropertyRestriction

noncomputable section

namespace PadicSections
namespace G

open B

def CharactersCommonOpenKernel : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      ∃ H' : Subgroup (towerGaloisGroup₂ k L A l S), ∃ hle : H' ≤ H, IsOpen (H' : Set (towerGaloisGroup₂ k L A l S)) ∧
        (H'.subgroupOf H).FiniteIndex ∧
        ∀ ch0 : H →* Multiplicative (ZMod l), IsOpen (ch0.ker : Set H) →
          ∀ (x : towerGaloisGroup₂ k L A l S) (hx : x ∈ H'), ch0 ⟨x, hle hx⟩ = 1

def NormCorestrictionKeyStatement : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S → ∀ z : ℕ → k, twRoots k l z →
    ∀ (r : ℕ) (Wc : Fin r → towerPlace k L A l S) (c : Fin r → towerGaloisGroup₂ k L A l S),
      (∀ i, ∃ V ∈ S, (Wc i).1.comap (algebraMap L _) = V.1) →
      (∀ V ∈ S, ∃! i, (Wc i).1.comap (algebraMap L _) = V.1) →
      (∀ i, twCan z (Wc i) (c i)) →
      ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      ∀ ψ : H →* Multiplicative (ZMod l), UnramifiedCharacterTransfer.ur c H ψ →
      (∀ ch0 : H →* Multiplicative (ZMod l), IsOpen (ch0.ker : Set H) → UnramifiedCharacterTransfer.ur c H ch0 →
        ∃ (H₁ : Subgroup (towerGaloisGroup₂ k L A l S)) (h1 : H₁ ≤ H), H₁.subgroupOf H = ch0.ker ∧
          ∃ hfi : (H₁.subgroupOf H).FiniteIndex, ∃ χ : H₁ →* Multiplicative (ZMod l),
            IsOpen (χ.ker : Set H₁) ∧ UnramifiedCharacterTransfer.ur c H₁ χ ∧
            (letI := hfi; UnramifiedCharacterTransfer.cor h1 χ) = ψ) →
      ψ = 1

end G
end PadicSections

end

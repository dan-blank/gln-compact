import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.CharacterDatum
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Statement

noncomputable section

namespace PadicSections
namespace G

open B

def StableOpenSubgroupEigenvalueData (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (σ : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S) : Prop :=
  twTowHyp k L A l S ∧ ∃ (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S), twFrob Q ph ∧
    ∃ (ga : towerGaloisGroup₂ k L A l S) (s : ℕ), 1 ≤ s ∧
      ∀ g, twIsConj (ph ^ s) g (ga⁻¹ * σ g * ga)

def CharacterEigenvalueCokernelBounded : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (σ : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S), StableOpenSubgroupEigenvalueData k L A l S σ →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
    ∀ hs : H ≤ H.comap σ.toMonoidHom, H ≤ H.comap σ.symm.toMonoidHom →
    ∃ e : ℕ, ∀ c : ℕ, ∀ ch : H →* Multiplicative (ZMod (l ^ c)), IsOpen (ch.ker : Set H) →
      ∃ ch' : H →* Multiplicative (ZMod (l ^ c)), IsOpen (ch'.ker : Set H) ∧
        ∀ g : H, ch g ^ (l ^ e) = ch' ⟨σ g.1, hs g.2⟩ / ch' g

end G
end PadicSections

end

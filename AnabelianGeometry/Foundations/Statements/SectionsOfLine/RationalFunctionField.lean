import AnabelianGeometry.Foundations.Statements.KummerTheory.SimultaneousPoints
import AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import AnabelianGeometry.Foundations.Statements.Places.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR

noncomputable section

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
def Hh (C : Subgroup (HE.GK K × HE.GK K)) (y g : HE.Cl K) : Prop := ∀ (b : ℕ) (s S : HE.Cl K), 3 ≤ b → s ^ l ^ b = y → S ^ l ^ b = g → (∀ q ∈ StabilizerSubcorrespondence C s, HasFrobeniusDegree₃ p q.1 0 → q.1 S = S) ∧
  ∃ (κ : ℤ_[l]) (c : HE.Cl K → HE.Cl K) (c₀ : HE.Cl K), InP p l κ ∧ c₀ ∈ HE.kSet (K := K) p ∧ c₀ ≠ 0 ∧ ∀ ζ₁ ζ₂ : HE.Cl K, ζ₁ ^ l ^ b = 1 → ζ₂ ^ l ^ b = 1 → c ζ₁ ^ l ^ b = c₀ ∧
    ((c ζ₁ / c ζ₂) ^ κ.appr b = ζ₁ / ζ₂ ∨ (c ζ₁ / c ζ₂) ^ κ.appr b = ζ₂ / ζ₁) ∧ KummerCharactersAgreeLAdicPower p l (StabilizerSubcorrespondence C s) ((s - ζ₁) / (s - ζ₂)) ((S - c ζ₁) / (S - c ζ₂)) κ
end

end AffineCurveCorrespondences
end G
end PadicSections

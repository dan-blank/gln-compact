import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLTower.GoodLevel

noncomputable section

namespace PadicSections
namespace G
namespace ProLTower

section
variable (l : ℕ) [Fact l.Prime] {F H : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (q : F →* H) (δ : F)
def ResidueSumZero : Prop := ∀ (V : Subgroup H) (B : Finset F) (n : ℕ) (ρ : F → ZMod (l ^ n)), IsOpen (V : Set H) → Tr ⊤ (V.comap q) B →
  ((∃ χ : F → ZMod (l ^ n), IsContinuousCharacterOn₂ (V.comap q) χ ∧ ∀ c ∈ B, χ (c⁻¹ * δ * c) = ρ c) ↔ ∑ c ∈ B, ρ c = 0)
def IsPuncturedTower (ψ : H ≃ₜ* H) (Q : ℕ) : Prop := CgProL l F ∧ Continuous q ∧ Function.Surjective q ∧ q.ker = PuncturedLineSections.Ncl {δ} ∧
  (∀ V : Subgroup F, IsOpen (V : Set F) → ∃ (n : ℕ) (x : Fin n → V), CgFreeOn l x) ∧ ResidueSumZero l q δ ∧
  ∃ (ψ' : F ≃ₜ* F) (c : F), (∀ g : F, q (ψ' g) = ψ (q g)) ∧ ψ' δ = c * δ ^ Q * c⁻¹
end
def U1 : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  (q : F →* H) (δ : F) (ψ : H ≃ₜ* H) (Q : ℕ), IsPuncturedTower l q δ ψ Q → CentralLiftsOnNonOpenSubgroups l H ∧ ∀ (V : Subgroup H) (χ : H → ZMod l), IsOpen (V : Set H) → IsContinuousCharacterOn₂ V χ →
  ∃ χ' : H → ℤ_[l], IsContinuousCharacterOn₂ V χ' ∧ ∀ g ∈ V, PadicInt.toZMod (χ' g) = χ g
end ProLTower
end G
end PadicSections

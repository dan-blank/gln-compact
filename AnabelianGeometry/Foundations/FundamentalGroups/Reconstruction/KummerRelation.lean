import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.SubgroupTowers

noncomputable section

namespace PadicSections
namespace G

section Kum
variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

def IsPrimitiveRootSystem {ka K : Type} [Finite ka] [Field K] (l : ℕ) (z : ℕ → M ka K l) : Prop :=
  ∀ a : ℕ, IsPrimitiveRoot (z a) (l ^ a) ∧ z (a + 1) ^ l = z a

def PrimePowerKummerRelation (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l)
    (S : Subgroup (Gal ka₂ K₂ l)) (a : ℕ) (f : M ka₂ K₂ l) (f' : M ka₁ K₁ l) : Prop :=
  f ≠ 0 ∧ f' ≠ 0 ∧ ∀ g ∈ S, ∀ (y : M ka₂ K₂ l) (y' : M ka₁ K₁ l), y ^ (l ^ a) = f →
    y' ^ (l ^ a) = f' → ∀ i : ℕ, g y = z a ^ i * y → al g y' = z' a ^ i * y'

end Kum

section Places
variable {F : Type} [Field F]

def HasOrderAtValuationSubring (V : ValuationSubring F) (f : F) (m : ℤ) : Prop :=
  ∃ t : F, V.valuation t < 1 ∧ (∀ a : F, V.valuation a < 1 → V.valuation a ≤ V.valuation t) ∧
    V.valuation f = V.valuation t ^ m

variable (F) in
abbrev ValuationDivisor₂ : Type := ValuationSubring F →₀ ℤ

def valuationSubringDivisorDegree (D : ValuationDivisor₂ F) : ℤ := D.sum fun _ m => m

def IsPrincipalValuationDivisor₂ (D : ValuationDivisor₂ F) : Prop :=
  D ⊤ = 0 ∧ ∃ f : F, f ≠ 0 ∧ ∀ V : ValuationSubring F, V ≠ ⊤ → HasOrderAtValuationSubring V f (D V)

end Places

def restrictValuationSubring {ka K : Type} [Finite ka] [Field K] {l : ℕ} (E : IntermediateField K (M ka K l))
    (V : ValuationSubring (M ka K l)) : ValuationSubring E :=
  V.comap E.val.toRingHom

end G
end PadicSections

end

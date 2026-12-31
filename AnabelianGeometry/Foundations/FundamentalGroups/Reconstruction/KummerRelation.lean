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

end G
end PadicSections

end

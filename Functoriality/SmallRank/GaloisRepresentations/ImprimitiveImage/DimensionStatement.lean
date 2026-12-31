import Mathlib

namespace ImprimitiveImage

open TensorProduct Matrix

universe u

def UpperTriangularContractionFamily : Prop :=
  ∀ (G O' A : Type u) [Group G] [CommRing O'] [CommRing A] [Algebra O' A] (m : ℕ) (𝔪 : Ideal O')
    (ρ' : G →* GL (Fin m) O') (g : GL (Fin m) A) (y : A),
    (∀ s i j, j < i → (ρ' s).val i j = 0) → (∀ s i j, ((ρ' s).val - 1) i j ∈ 𝔪) →
    ∃ ρt : G →* GL (Fin m) A,
      (∀ s, (g⁻¹ * ρt s * g).val * diagonal (fun i : Fin m => y ^ (m - 1 - i.val)) =
        diagonal (fun i : Fin m => y ^ (m - 1 - i.val)) * (ρ' s).val.map (algebraMap O' A)) ∧
      (∀ s i j, j < i → (g⁻¹ * ρt s * g).val i j = 0) ∧
      (∀ s i, (g⁻¹ * ρt s * g).val i i = algebraMap O' A ((ρ' s).val i i)) ∧
      (∀ s i j, ((ρt s).val - 1) i j ∈ 𝔪.map (algebraMap O' A)) ∧
      (∀ (φ : A →ₐ[O'] O') (g₀ : GL (Fin m) O'), φ y = 1 → g.val.map φ = g₀.val →
        ∀ s, (ρt s).val.map φ = (g₀ * ρ' s * g₀⁻¹).val) ∧
      (∀ φ : A →ₐ[O'] O', φ y = 0 → g.val.map φ = 1 →
        ∀ s, (ρt s).val.map φ = diagonal (fun i => (ρ' s).val i i))

end ImprimitiveImage

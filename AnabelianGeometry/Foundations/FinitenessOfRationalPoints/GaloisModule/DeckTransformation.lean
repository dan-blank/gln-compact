import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.MatrixLogarithm
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.CyclotomicFrobenius

open Matrix

namespace PadicSections
namespace B

abbrev S9T (p : ℕ) [Fact p.Prime] (g : ℕ) := Fin g × Bool → ℤ_[p]

def ClosedLowerCentralThird (Fg : Type) [Group Fg] [TopologicalSpace Fg] : Set Fg :=
  closure (((⊤ : Subgroup Fg).lowerCentralSeries 2) : Set Fg)

structure AutomorphismCorner (p : ℕ) [Fact p.Prime] (g : ℕ) (Fg : Type) [Group Fg] [TopologicalSpace Fg]
    (ab : Fg → S9T p g) where
  gr : Type
  [addCommGroup₂ : AddCommGroup gr]
  [gradedModule₃ : Module ℤ_[p] gr]
  cor : MulAut Fg → (S9T p g →ₗ[ℤ_[p]] gr)
  ad : S9T p g →ₗ[ℤ_[p]] (S9T p g →ₗ[ℤ_[p]] gr)
  tw : MulAut Fg → (gr →ₗ[ℤ_[p]] gr)
  cor_mul : ∀ β₁ β₂ : MulAut Fg, (∀ f, ab (β₁ f) = ab f) → (∀ f, ab (β₂ f) = ab f) →
    cor (β₁ * β₂) = cor β₁ + cor β₂
  cor_conj : ∀ t, cor (MulAut.conj t) = ad (ab t)
  ad_inj : Function.Injective ad
  cor_zero : ∀ β : MulAut Fg, (∀ f, ab (β f) = ab f) → cor β = 0 → ∀ f, f⁻¹ * β f ∈ ClosedLowerCentralThird Fg
  tw_mul : ∀ θ₁ θ₂, tw (θ₁ * θ₂) = tw θ₁ ∘ₗ tw θ₂
  tw_conj : ∀ t, tw (MulAut.conj t) = LinearMap.id
  equiv : ∀ (θ : MulAut Fg) (M : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]),
    (∀ f, ab (θ f) = M *ᵥ ab f) →
    (∀ β : MulAut Fg, (∀ f, ab (β f) = ab f) → ∀ v, cor (θ * β * θ⁻¹) (M *ᵥ v) = tw θ (cor β v)) ∧
    ∀ u v, ad (M *ᵥ u) (M *ᵥ v) = tw θ (ad u v)

attribute [instance] AutomorphismCorner.addCommGroup₂ AutomorphismCorner.gradedModule₃

end B
end PadicSections

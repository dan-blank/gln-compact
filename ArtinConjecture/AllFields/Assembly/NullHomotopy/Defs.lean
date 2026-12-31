import Mathlib
noncomputable section
open CategoryTheory MonoidalCategory
namespace ArtinAllFields.Top
variable {Λ Γ : Type} [CommRing Λ] [Group Γ]

def IsNullHomotopicInDegree {X Y : ChainComplex (ModuleCat.{0} Λ) ℕ} (φ : X ⟶ Y) (k : ℕ) : Prop :=
  ∃ (h : X.X (k - 1) ⟶ Y.X k) (h' : X.X k ⟶ Y.X (k + 1)), φ.f k = X.d k (k - 1) ≫ h + h' ≫ Y.d (k + 1) k

def Null {P P' : Rep.{0} Λ Γ} (φ : P ⟶ P') (k : ℕ) : Prop := IsNullHomotopicInDegree ((groupHomology.chainsFunctor Λ Γ).map φ) k

structure Small [IsLocalRing Λ] (I : Ideal Λ) (P : Rep.{0} Λ Γ) (T : P ⟶ P) (k g : ℕ) : Prop where
  card : ENat.card (groupHomology (P ⊗ Rep.trivial Λ Γ (IsLocalRing.ResidueField Λ)) k) ≤ g
  kills : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], (∀ a ∈ I, ∀ m : M, a • m = 0) →
    (groupHomology.functor Λ Γ k).map (T ▷ Rep.trivial Λ Γ M) = 0

variable {B S : Type} [CommRing B] [Algebra Λ B] [AddCommGroup S] [Module Λ S] [Module B S] [IsScalarTower Λ B S] {Δ : Type}

variable (Λ S) in
def Higman [Group Δ] [Fintype Δ] (δ : Δ → B) : Prop := ∃ ψ : S →ₗ[Λ] S, ∀ s, ∑ x, δ x • ψ (δ x⁻¹ • s) = s

end ArtinAllFields.Top

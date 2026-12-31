import ArtinConjecture.AllFields.GammaSpaces.AdamsTower.Main
import ArtinConjecture.AllFields.GammaSpaces.StableHomology.ChangeOfRing
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable {p : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I]

theorem spherical_of_ext {X Y : I ⥤ GSp}
    (h : ∀ n : ℤ, 1 ≤ n → ∀ φ : (chD (ZMod p) I).obj X ⟶ ((chD (ZMod p) I).obj Y)⟦n⟧, φ = 0)
    (φ : (chD (ZMod p) I).obj X ⟶ (chD (ZMod p) I).obj Y) : Spherical X Y φ := AdamsTower.spherical h φ

theorem exists_moore (M : D (ZMod p) I) [M.IsLE 0] (h : ∀ n : ℤ, 2 ≤ n → ∀ φ : M ⟶ M⟦n⟧, φ = 0) :
    ∃ X : I ⥤ GSp, Nonempty ((chD (ZMod p) I).obj X ≅ M) := AdamsTower.exists_obj M h

end ArtinAllFields.GammaSpaceModel

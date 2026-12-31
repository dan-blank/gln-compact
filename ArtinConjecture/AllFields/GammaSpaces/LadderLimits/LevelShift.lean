import ArtinConjecture.AllFields.GammaSpaces.LadderLimits.Basic
import ArtinConjecture.AllFields.GammaSpaces.CyclicTower.WreathProduct
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim

attribute [local irreducible] H IsTateEquivalence IsEqv
variable (S : Type) (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] (n : ℕ)

abbrev lat (k : ℕ) : ℕ × SingleObj (Lat S (p ^ k)) ⥤ ℕ × SingleObj (LayerGroup S (p ^ k)) :=
  (𝟭 ℕ).prod (SemidirectProduct.inl : _ →* LayerGroup S (p ^ k)).toFunctor
abbrev up (k : ℕ) := (𝟭 ℕ).prod (Mid.up S (step p k)).toFunctor
abbrev gal (k c : ℕ) := cyc (Mid.c S (step p k)) ⋙ Prod.sectR c (SingleObj (Mid S (step p k)))

lemma card_gal (k : ℕ) : Nat.card (Subgroup.zpowers (Mid.c S (step p k))) = p := by rw [Nat.card_zpowers, Mid.orderOf_c]

def Raise (s : ℕ → ℕ) : Prop := ∀ L : Ladders S p κ n, ∃ L' : Ladders S p κ n,
  ∀ k, IsHomologyShift p (s k) ((scalarDiagramRestriction κ (lat S p k)).obj (L.X k)) ((scalarDiagramRestriction κ (lat S p k)).obj (L'.X k))

variable {S p κ n}

lemma Raise.zero : Raise S p κ n 0 := fun L => ⟨L, fun _ => .of_iso (.refl _)⟩

end ArtinAllFields.GammaSpaceModel.Lim

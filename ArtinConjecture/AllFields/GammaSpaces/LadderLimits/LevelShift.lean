import ArtinConjecture.AllFields.GammaSpaces.LadderLimits.Basic
import ArtinConjecture.AllFields.GammaSpaces.CyclicTower.WreathProduct
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim

attribute [local irreducible] H IsTateEquivalence IsEqv
variable (S : Type) (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] (n : ℕ)

abbrev up (k : ℕ) := (𝟭 ℕ).prod (Mid.up S (step p k)).toFunctor
abbrev gal (k c : ℕ) := cyc (Mid.c S (step p k)) ⋙ Prod.sectR c (SingleObj (Mid S (step p k)))

lemma card_gal (k : ℕ) : Nat.card (Subgroup.zpowers (Mid.c S (step p k))) = p := by rw [Nat.card_zpowers, Mid.orderOf_c]

variable {S p κ n}

end ArtinAllFields.GammaSpaceModel.Lim

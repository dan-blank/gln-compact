import GaussianModel.FormsAsCovers.ShearedStability.StableValues.Defs
import GaussianModel.Ramanujan.Stability.RoughCuts.Main
import Mathlib.CategoryTheory.Triangulated.Adjunction

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits Filter Topology Real RamanujanBound RamanujanBound.Descent
open scoped ENNReal

variable {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated V]
  {M : Type*} [Category M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]

structure Induced (T : Cond M) (S : Cond V) (U : M → V) : Prop where
  mem (X) : T.P X ↔ S.P (U X)
  Z (X) : T.Z X = S.Z (U X)
  mass_le (X) : T.mass X ≤ S.mass (U X)
  le_mass (X) : S.mass (U X) ≤ 2 * T.mass X
  below {θ X} : T.below θ X → S.below (θ + 1 / 5) (U X)
  above {θ X} : T.above θ X → S.above (θ - 1 / 5) (U X)
  of_below {θ X} : S.below θ (U X) → T.below (θ + 1 / 5) X

variable [IsTriangulated V] [IsTriangulated M]

variable [HasCoproducts.{0} V] [HasProductsOfShape ℕ V] [HasCoproducts.{0} M] [HasProductsOfShape ℕ M]

end FormsAsCovers.Shear

import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.DecompositionAndGeometricGroups
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace P
open DworkFamily.M.MonodromyDecompositionGroup
open DworkFamily.M.DworkMonodromyPermutation (tt_ne root_const)

def sm {n : ℕ} {K : Type} [Field K] (c : Kˣ) (A : GL (Fin n) K) : GL (Fin n) K where
  val := (c : K) • A.val
  inv := ((c⁻¹ : Kˣ) : K) • A⁻¹.val
  val_inv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul]; simp
  inv_val := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul]; simp

end P

end DworkFamily.R

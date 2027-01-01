import Mathlib
import ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.UnitMoves
import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main

set_option autoImplicit false
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting PadicHodge

namespace ArtinGaloisProofs.ConnectingCharacterSums
noncomputable section
variable {p : ℕ} [Fact p.Prime]


theorem red_of_near {n : ℕ} {σ : Rep n (Ol p)} {g : G}
    (h : ∀ i j, ‖((gen σ g).val - 1) i j‖ < 1) : red σ g = 1 := by
  ext i j
  have h2 : IsLocalRing.residue (Ol p) (((σ g).val - 1) i j) = 0 :=
    res_zero (lt_of_eq_of_lt (congrArg norm (by by_cases e : i = j <;> simp [gen, e])) (h i j))
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h2
  refine h2.trans ?_
  change _ = (1 : Matrix (Fin n) (Fin n) (kl p)) i j
  rw [Matrix.one_apply, Matrix.one_apply, apply_ite (IsLocalRing.residue _), map_one, map_zero]

end
end ArtinGaloisProofs.ConnectingCharacterSums

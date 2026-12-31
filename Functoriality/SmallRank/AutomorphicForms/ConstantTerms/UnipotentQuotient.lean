import Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Functoriality.SmallRank.Statements.SymplecticTransfer.GeneralLinearStatements
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.WhittakerExpansion
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 : ℝ}
open CellEstimates.MirabolicSeriesAndConstantTerms
section pair
variable {A B : Type} [CommRing A] [CommRing B] {m : ℕ}
theorem mem_unipotentGroup_iff_unitriangular {k : ℕ} {u : GL (Fin k) A} : u ∈ NN k A ↔ UniT u :=
  ⟨fun h i j hj => (h i j (Nat.zero_le _) hj).trans (by simp [Matrix.one_apply, eq_comm]),
    fun h i j _ hj => (h i j hj).trans (by simp [Matrix.one_apply, eq_comm])⟩
theorem x1supA_succ (u : Matrix (Fin (m + 1)) (Fin (m + 1)) A) :
    supA u = ∑ i : Fin m, u i.castSucc i.succ := by
  rw [superdiagonalSum_fin, Fin.sum_univ_castSucc]
  have : ∑ j : Fin (m + 1), (if (j : ℕ) = (Fin.last m : ℕ) + 1 then u (Fin.last m) j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => if_neg (by have := j.2; simp; omega)
  rw [this, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i.succ, if_pos (by simp)]
  · intro j _ hj
    exact if_neg fun h => hj (Fin.ext (by simpa using h))
  · simp
theorem unipotentCharacter_eq_superdiagonalSum (f : A → ℂ) (u : GL (Fin (m + 1)) A) : unipotentGenericCharacter f u = f (supA u.val) := by
  rw [x1supA_succ]; rfl
variable [TopologicalSpace A] [TopologicalSpace B]
end pair
variable (F S0) in
@[reducible] def algebraPlaceProduct : Algebra F (RR F S0) := (toSemilocalRing F S0).toAlgebra
attribute [local instance] algebraPlaceProduct
variable {m : ℕ}
end SymplecticTransfer

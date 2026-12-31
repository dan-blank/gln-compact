import GaussianModel.Foundations.Moduli.Matrices.Defs
import GaussianModel.Foundations.Moduli.Matrices.Inequality
import GaussianModel.Foundations.Sites.PermutationStableClasses

noncomputable section
namespace GaussianFoundations.Moduli.Matrices
open Module Filter Topology
variable {I : Type} {t : I → I → ℝ}

variable (I) in
def realTables : Set (I → I → ℝ) :=
  closure {t | ∃ (m : ℕ) (B : I → Submodule ℝ (EuclideanSpace ℝ (Fin m))) (u r : ℝ), 0 < u ∧ ∀ i j, t i j = u * dims (B i) (B j) - r}

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

local instance ranks : RankLattice (Submodule ℝ V) where
  rk U := finrank ℝ U
  rk_bot := by simp
  rk_sup_add_inf A B := mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B
  rk_strictMono _ _ h := Nat.cast_lt.2 (Submodule.finrank_lt_finrank_of_lt h)

end

variable {L Ω : Lin}

def Ordinary [Ranked L] (P : Class L) : Prop :=
  ∀ ⦃I ι : Type⦄ [Finite I] [Finite ι] (X : I → L.Sub ι), (∀ i, P (X i)) → (fun i j => rk (X i ⊓ X j)) ∈ realTables I

end GaussianFoundations.Moduli.Matrices

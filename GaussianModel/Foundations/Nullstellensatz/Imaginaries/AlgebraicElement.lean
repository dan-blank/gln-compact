import GaussianModel.Foundations.Nullstellensatz.Imaginaries.Classes

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Imaginaries
open Galois Filter Topology Set

variable {K L Ω : Lin} [Tensor K] [Tensor L] [Tensor Ω] {m : ℕ} {τ : TypeOverField K (SingletonIndex m)}

@[simp] theorem only_eta {Ω : Lin} (B : Family (SingletonIndex m) Ω) : Family.only (B m .mk) = B := by funext n a; cases a; rfl
@[simp] theorem only_mk {Ω : Lin} (X : Ω.Sub (Fin m)) : Family.only X m .mk = X := rfl
def usual (π : TypeOverField K (SumIndex (SingletonIndex m) (SingletonIndex m))) : ℝ := π.gap (.var (.inr (.inl .mk))) (.var (.inr (.inr .mk)))

@[simp] theorem onPair_usual (j : SitedFieldEmbedding K Ω) (B B' : Family (SingletonIndex m) Ω) : onPair usual j B B' = dist (B m .mk) (B' m .mk) := Family.gap_type ..

variable [Complete K]

end GaussianFoundations.Nullstellensatz.Imaginaries

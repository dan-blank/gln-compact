import GaussianModel.Foundations.Statement.Nullstellensatz.DeFinetti
import GaussianModel.Foundations.Statement.Nullstellensatz.Hensel
import GaussianModel.Foundations.Nullstellensatz.Spins.Power

noncomputable section
namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Set

structure Closed (K : Lin) [Tensor K] [Complete K] : Prop where
  rich : Rich K
  closed : SeparablyClosed K

variable {K F : Lin} [Tensor K] [Tensor F] [Complete F]

def Hidden (j : SitedFieldEmbedding K F) (ε : ℝ) (m : RankOneConstantFlag F) : Prop :=
  ∀ (S : Set Site) (Y : K.Sub Unit) (ν : RankOneConstantFlag F) (T s : ℝ), S.Countable → (∀ t, On Sᶜ (m t)) → (∀ t, On S (ν t)) →
    (∃ A : Finset ℝ, ν.LawSupportedIn A) → ν.LawSupportedIn (Icc 0 T) → (∀ X : F.Sub Unit, On S X → rk (j Y ⊓ X) ≤ rk Y * rk X + s) →
      (ν + m).meanOn (j Y) ≤ ε + rk Y * ν.mean + T * s

end FiniteCoverTheory.ApproximateModules

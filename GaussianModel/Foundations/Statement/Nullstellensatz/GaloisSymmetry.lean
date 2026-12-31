import GaussianModel.Foundations.Statement.Nullstellensatz.MeanField

namespace GaussianFoundations.Nullstellensatz
open Galois Set
open scoped Matrix

section
variable {K L : Lin} [Tensor K] [Complete K] [Tensor L] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {n : ℕ}

structure Spins.IsSpin (P : Spins) (i : SitedFieldEmbedding K L) (γ : Galois.Action G L) (u : Label L G) : Prop where
  faithful : γ.Faithful
  fixed : γ.fixed = i.range
  normal : γ.Normal u
  «on» : u.In (On (P.sites {0}))

end

end GaussianFoundations.Nullstellensatz

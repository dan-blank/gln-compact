import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Branches
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Statement
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.SecondFactorCoefficient

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Divisor Filter Topology MeasureTheory Finset Numbers

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {𝓛 : LeafFamily v} {u : ℕ → ℝ}
  {β φ ψ : Profile G} {b ε : ℝ} {N U : Set G} {g : G} {Q Q' : ℕ → Set Site} {r r' : ℕ → Root Ω G P} {X Y : ℕ → Ω.Sub Unit}

namespace Pair

variable (p : Pair v u β)

include p in
theorem pos (n) : 0 < u n := one_pos.trans_le (p.one_le n)

variable (rem : (Frames.mk v.frames b N).Remainders) (a : p.Apart Q Q') (h : IsBoundedRootSequence v u Q r) (h' : IsBoundedRootSequence v u Q' r')

include rem a h h'

end Pair

end SteinbergRankThree.Picard.Modules

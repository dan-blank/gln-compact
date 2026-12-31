import GaussianModel.SteinbergRankThree.Surface.Frames

namespace SteinbergRankThree.Frames

open GaussianFoundations Maass Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P ι : Type} [MulAction G P] (S : Frames Ω G P)

def Remainders : Prop := ∀ ⦃T T' ψ⦄, S.Fits T ψ → S.Fits T' ψ → Disjoint T.sites T'.sites → ∀ a ≤ ψ, ∀ b ≤ ψ, T.D T' (a ⊓ b) = T.D T' a ⊔ T.D T' b

end SteinbergRankThree.Frames

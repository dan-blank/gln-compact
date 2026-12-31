import GaussianModel.SteinbergRankThree.Frames.RationalField

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {ι : Type} [Finite ι]
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] (v : S.Var)

def Polynomial (X : Sys Ω) : Prop := ∀ k : ℕ, ∃ C : ℕ, ∀ᶠ m : ℕ in atTop, (X ^ m).hull v.const ((m : ℝ) ^ (C + k)) ≤ (m : ℝ) ^ C

variable {v}

end SteinbergRankThree.Surface.Var

import GaussianModel.SteinbergRankThree.Surface.Polarisation.JetDecomposition

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations GaussianFoundations.Galois Maass Stars Filter Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P ι : Type} [MulAction G P] [Fintype ι]

variable (Ω G P) in
structure Pair where
  T : Frame Ω G P
  N : ℤˣ → Ω.Sub Unit
  sites : Set Site
  countable : sites.Countable
  subset : T.sites ⊆ sites
  le (s) : N s ≤ T.space
  on_N (s) : On sites (N s)

end SteinbergRankThree.Picard.Wild

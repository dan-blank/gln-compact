import GaussianModel.SteinbergRankThree.Descent.Flat.Projection
import GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Translates.Classes

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Family Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}

variable (v) in
def shift (u : ℕ → G) (X : ℕ → Sys Ω) (n : ℕ) : Sys Ω := (X n).map (v.act (u n)).toPPoint

variable [v.Pointed] {𝓕 : Family v.variety} {X Y : ℕ → Sys Ω} {Z : Sys Ω} {c ε : ℝ} {D : v.variety.Cl} {K : Set G} {u : ℕ → G}

end SteinbergRankThree.Surface.Var

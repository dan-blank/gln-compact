import GaussianModel.SteinbergRankThree.Descent.Flat.Defs
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Identification
import GaussianModel.RankTwo.Multipliers.Nagata.TermClasses

noncomputable section

namespace SteinbergRankThree.Descent.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Hodge.Variety Ω} {K : RankTwoForms.Ground} (σ : Same V K) {X Y : Sys Ω} {u : ℕ → ℕ}

abbrev image (X : Sys Ω) : Sys (RankTwoForms.Fun K.k) := X.map σ.emb.toPPoint

end SteinbergRankThree.Descent.Pads

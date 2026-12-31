import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RootModule.NullSpace
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Roots

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Lower

variable {Ω : Lin} [Tensor Ω]

variable [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)

def Root.Thick (r : Root Ω G P) (X : Sys Ω) (u : ℝ) (γ : Profile G) (δ : ℝ) : Prop := ∀ F : Set Site, F.Countable → Disjoint F r.sites → ∃ p N A,
  Based v r.frame p N A Fᶜ ∧ sys N A = X ∧ r.source = r.frame.space ⊓ (p.space ⊓ N) ∧ r.unit = u ^ 2 * (r.frame.unit * (p.unit * γ.area * exc N A)) ∧
    NearlyInThickJets v r.frame p N A r.null γ (u • (Lower.exists_isCell S).choose) δ

variable [v.Pointed]

variable {v} {𝓕 : Family v.variety} {Y : ℕ → Sys Ω}

end SteinbergRankThree.Picard.Modules

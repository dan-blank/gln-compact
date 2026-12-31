import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch.SubquotientDimension
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.Realisation
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch.ThirdDifferences
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.SharpLowerBound
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.GeneralSections
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LineBundleExactness.GradedModule

namespace SteinbergRankThree.Picard.Modules.Count

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Flat Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {κ ω : ℕ → ℝ} {Q : ℕ → Pair Ω} {Y L L' : ℕ → Sys Ω} {σ : ℝ}

section

variable {V : Variety Ω} {𝓕 : Family V} {X : Sheaf V} {g : Copy V} {b c M : ℕ → Ω.Sub Unit} {x : ℕ → Four Ω}

@[simps] def four (X : Sheaf V) (n : ℕ) : Four Ω := ⟨X.source n, X.kernel n, X.top n ⊔ X.low n, X.bot n⟩

variable (e : ∀ᶠ n in 𝓕.𝒰, Q n = (four X n).pair) (t : Tendsto (fun n => X.rank n / κ n) 𝓕.𝒰 (𝓝 σ)) (p : 0 < σ)

include e t p

end

variable [IsRich Ω] [IsAddTorsionFree Ω.M] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed] {𝓕 : Family v.variety}
  {𝓛 : LeafFamily v} {φ : ℕ → Profile G} {X : Sheaf v.variety} {B : Fin 3 → LeafSequence 𝓕 𝓛}

variable (u : 𝓕.𝒰 = hyperfilter ℕ) (thin : IsThin S φ)

include u thin

end SteinbergRankThree.Picard.Modules.Count

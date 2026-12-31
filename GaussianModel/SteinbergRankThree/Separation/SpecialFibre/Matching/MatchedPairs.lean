import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Matching.PairTests
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.RationalMultipliers

noncomputable section
namespace SteinbergRankThree.Separation.Matching
open GaussianFoundations Lin.Sub Filter Topology Coords

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {good : Val K → CMPoint → Prop} {ε : ℝ}

structure Pair (𝒞 : Coords K) (good : Val K → CMPoint → Prop) where
  P : Val K
  (y y' : CMPoint)
  left : good P y
  right : good P y'

abbrev Pair.gap (ω : Pair 𝒞 good) (R : ℝ) (a : 𝒞.A) (u u' : RealAddress) : ℝ := 𝒞.meanGap ω.P R a ω.y ω.y' (re u) (re u')

variable (F : Filter (Pair 𝒞 good))

def Collides : Prop := ∀ a, ∀ ε > 0, ∀ᶠ ω in F, 𝒞.gap ω.P a ω.y ω.y' 0 0 ≤ ε

variable {F} {u u' v v' : Pair 𝒞 good → RealAddress}

end SteinbergRankThree.Separation.Matching

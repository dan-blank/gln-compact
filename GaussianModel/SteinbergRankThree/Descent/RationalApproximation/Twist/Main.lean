import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.PieceSections
import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.FullSystems.Basic
import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Noether.Intersection

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology RankTwoForms

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {s ε θ η t L Λ : ℝ}

variable {u : ℕ → ℕ} {X : ℕ → Sys (Fun F.k)} {P M W : ℕ → Sys (Fun K.k)}

local notation "𝓚" => Varieties.scale (Variety.family (Surf.V (Ground.S K))) u
local notation "𝓕" => Varieties.scale (Variety.family (Surf.V (Ground.S F))) u

variable (e u) in
noncomputable abbrev Twist.change : Changes 𝓚 𝓕 := e.change.toChange.family.scale u

variable (e) {N : ℕ → (Fun F.k).Sub Unit} {R A : ℕ → (Fun K.k).Sub Unit}

end SteinbergRankThree.Descent

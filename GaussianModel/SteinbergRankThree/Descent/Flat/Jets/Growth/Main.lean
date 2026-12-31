import GaussianModel.SteinbergRankThree.Descent.Flat.Projection
import GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.StableHulls
import GaussianModel.SteinbergRankThree.HodgeIndex.BrunnMinkowski.Main

namespace SteinbergRankThree.Hodge.Growth
open GaussianFoundations GaussianFoundations.Galois Maass Family Variety Filter Topology

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {X Z : ℕ → Sys Ω} {h : V.Cl} {c d r ε : ℝ}

structure Gauge (h : V.Cl) : Prop where
  sharp : V.IsSharp
  tame : V.IsTame
  nef : Nef h
  one : h ⬝ h = 1
  width : ∃ C, ∀ X w, V.Width X w → h ⬝ V.cls X ≤ C * w

end SteinbergRankThree.Hodge.Growth

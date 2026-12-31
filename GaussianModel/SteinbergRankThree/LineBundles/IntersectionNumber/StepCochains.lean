import GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.RotatedMesh
import GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Colourings

noncomputable section

namespace SteinbergRankThree.Bundles.Number

open Half Half.Vertex Lam Set MeasureTheory Function

variable [Datum]

structure Step (f : RealForm) (θ : ℝ) where
  F : G → Vertex → Vertex → Vertex → ℝ
  isKernel : IsKernel Γ F
  swap (g u v w) : F g v u w = -F g u v w
  rotate (g u v w) : F g v w u = F g u v w
  near (g u v w) : |f.area g u v w - F g u v w| ≤ θ
  T : Tiling Γ G Vertex
  value : Fin T.n → Fin T.n → Fin T.n → ℝ
  eq (g u v w) : building.Adj u v → building.Adj u w → value (T.col g u) (T.col g v) (T.col g w) = F g u v w

variable {f f' : RealForm} {θ : ℝ}

namespace Step

variable (S : Step f θ) (S' : Step f' θ) (ρ : ZMod 3)

abbrev Pair := Fin S.T.n × Fin S'.T.n × Fin 3

def mul (a b c : S.Pair S') : ℝ := if [a.2.2, b.2.2, c.2.2].Nodup then S.value a.1 b.1 c.1 * S'.value a.2.1 b.2.1 c.2.1 else 0

variable {P Δ H : Type} [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H] (x x' : Map P Δ H Hs Γ G)

end Step

variable {P Δ H : Type} [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H] [IsLamination P Δ H]
  {x x' : Map P Δ H Hs Γ G} {ρ : ZMod 3}

end SteinbergRankThree.Bundles.Number

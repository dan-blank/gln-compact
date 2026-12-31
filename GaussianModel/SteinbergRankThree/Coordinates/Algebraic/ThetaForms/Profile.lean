import GaussianModel.SteinbergRankThree.Lamination.Cells.Profiles
import GaussianModel.SteinbergRankThree.Surface.Profile.Area

namespace SteinbergRankThree.Coordinates.Theta.Forms
open Filter Topology Maass Lam MeasureTheory Set
open scoped Pointwise

variable [Datum] {V : Set G} {δ : ℝ}

structure Shape (V : Set G) (δ : ℝ) where
  (Z₀ W Z₁ Z₂ : Set G)
  α : Profile 𝔾
  compact₀ : IsCompact Z₀
  compact₁ : IsCompact Z₁
  isOpen : IsOpen W
  isOpen₂ : IsOpen Z₂
  finite₂ : volume Z₂ ≠ ⊤
  le₀ : Z₀ ⊆ V
  le : W ⊆ V
  le₁ : Z₁ ⊆ Z₂
  le₂ : Z₂ ⊆ V
  div_le : Z₀ / Z₀ ⊆ V
  mul_le : W / Z₀ * Z₁ ⊆ Z₂
  pos₀ : 0 < volume.real Z₀
  pos₁ : 0 < volume.real Z₁
  near : volume.real Z₂ ≤ (1 + δ) * volume.real Z₁
  area_le : haarRatio * α.area ≤ (1 + δ) * volume.real Z₀
  le_one (u) : α u ≤ 1
  eq_one : ∀ g ∈ Z₀, α (onLeaf 1 g) = 1
  support_le : tsupport α ⊆ onLeaf 1 '' W

end SteinbergRankThree.Coordinates.Theta.Forms

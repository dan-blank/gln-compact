import GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.TriangularRank

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal

variable {R : Type} [Sections R] {𝔾 : Type} [Group 𝔾] [MulSemiringAction 𝔾 R] {𝓜 : AddSubgroup R} {e f u f' u' m : R} {t w T C : ℝ}

namespace Geometry
variable (Y : Geometry R) {𝔤 : AddSubgroup R}

structure IsColumns (w : ℝ) (𝔤 : AddSubgroup R) : Prop where
  le : 𝔤 ≤ sec R w
  mul {u c : R} : u ∈ 𝔤 → c ∈ consts R → u * c ∈ 𝔤
  closed {x : ℕ → R} : (∀ n, x n ∈ 𝔤) → ∀ᶠ L in Y.limits, L x ∈ 𝔤

variable {Y}

end Geometry
end FormsAsCovers.Blur

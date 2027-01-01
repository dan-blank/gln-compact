import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.LatticeChainInjection
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.FreeModuleGrid

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open GaussianFoundations.Laurent QuaternionForms Grand.Limit Submodule Wild.Base

variable {P : Type} [Divisors P] {d j : ℕ} {X : Model P d} (Y : X.Over) {u v R : P → ℝ}

structure IsBranch (u v R : P → ℝ) (j : ℕ) : Prop where
  convex : IsConvex R
  le : u + j • v⁺ ≤ R
  ge : ∃ k : ℕ, R ≤ u + j • v⁺ + k • R⁺

namespace IsBranch
variable {Y} {x ξ : (Fn Y)ˣ} (h : IsBranch u v R j) (slow : IsMonomial Y u x) (fast : IsMonomial Y v ξ)
include h fast

include slow

end FormsAsCovers.Summit.Far.Long.IsBranch

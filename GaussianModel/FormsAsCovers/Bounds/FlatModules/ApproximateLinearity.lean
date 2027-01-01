import GaussianModel.FormsAsCovers.Bounds.FlatModules.Weights
import GaussianModel.FormsAsCovers.Bounds.FlatModules.ModuleMixtures
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex

namespace FormsAsCovers.Bound.Flat
open Filter Topology Set

namespace Band
variable {Λ : Type} [Ring Λ] {𝔹 : Band Λ} {c : ℕ} {μ : ∀ ⦃V⦄, Mod Λ V → ℝ} {η C : ℝ} {V V' : Values} {W : Mod Λ V} {W' : Mod Λ V'}

variable (𝔹) in
def IsFirm : Prop := ∀ ⦃c⦄, 2 ≤ c → ∀ ⦃v w⦄, 𝔹.IsGeneric c v → 𝔹.IsGeneric c w → v c 0 = w c 0 → v c ≤ w c → ∀ a, w c a ≤ v c a

end Band
end FormsAsCovers.Bound.Flat

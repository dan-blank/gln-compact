import GaussianModel.FormsAsCovers.Bounds.FlatModules.ModuleMixtures

noncomputable section
namespace FormsAsCovers.Bound.Flat
open Submodule Finset

variable {Λ : Type} [Ring Λ] {V : Values} {B X : Mod Λ V} {K K' : Submodule V.R B.M} {p q t u : Λ}

namespace Band
open Flat.Mod
variable (𝔹 : Band Λ) {b c k : ℕ} {μ : ∀ ⦃V⦄, Mod Λ V → ℝ} {L : (Λ → ℝ) →L[ℝ] ℝ} {g : Λ} {η A C : ℝ}

def Rigid (η : ℝ) (c : ℕ) (L : (Λ → ℝ) →L[ℝ] ℝ) (g : Λ) (A : ℝ) : Prop := ∀ ⦃V V'⦄ ⦃W : Mod Λ V⦄ ⦃W' : Mod Λ V'⦄, 𝔹.Depth c W → 𝔹.Depth c W' →
  W.len = W'.len → W.corank ≤ W'.corank → |L (W'.corank - W.corank)| ≤ η * W'.len + A * (W'.corank g + 𝔹.defect c W')

structure Fits (η : ℝ) (μ : ∀ ⦃V⦄, Mod Λ V → ℝ) (c : ℕ) (L : (Λ → ℝ) →L[ℝ] ℝ) (g : Λ) (A : ℝ) : Prop where
  pos : 0 < η
  mem : g ∈ 𝔹.G
  nonneg : 0 ≤ A
  norm {w d} : (∀ i, |w i| ≤ d) → |L w| ≤ A * d
  near {V : Values} {W : Mod Λ V} : 𝔹.Depth c W → |μ W - L W.corank| ≤ η * W.len + A * W.corank g
  rigid : 𝔹.Rigid η c L g A

variable (B) in
def share (c k : ℕ) (K : Submodule V.R B.M) (a : Λ) : ℝ := ∑ l ∈ range k,
  (B.dim (K ⊓ B.im ((𝔹.y ^ c) ^ l)) - B.dim (K ⊓ B.im (𝔹.y ^ c * (𝔹.y ^ c) ^ l) ⊔ (K ⊓ B.im ((𝔹.y ^ c) ^ l)).map (B.act a)))

variable {𝔹}

end Band
end FormsAsCovers.Bound.Flat

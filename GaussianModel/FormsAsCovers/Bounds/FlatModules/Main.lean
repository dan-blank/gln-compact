import GaussianModel.FormsAsCovers.Bounds.FlatModules.ApproximateLinearity

noncomputable section
namespace FormsAsCovers.Bound.Flat.Band
open Filter Topology

variable {Λ I J : Type} [Ring Λ] (𝔹 : Band Λ) {μ ν : ∀ ⦃V⦄, Mod Λ V → ℝ} {η ε C D θ : ℝ} {V : I → Values} {U : J → Values} (m : ℕ → Λ → ℝ)

structure IsWeight : Prop where
  one : m 1 0 = 1
  generic : ∀ b ≥ 2, 𝔹.IsGeneric b fun c => m (min c b)

def Below (b : ℕ) (θ : ℝ) (w u : ℕ → Λ → ℝ) : Prop :=
  ∀ f : (ℕ → Λ → ℝ) →L[ℝ] ℝ, (∀ v, 𝔹.IsGeneric b v → f v ∈ Set.Icc 0 (v 1 0)) → f w ≤ f u + θ

structure IsBoxes (D θ : ℝ) (l : Filter I) (b : I → ℕ) (B : ∀ i, Mod Λ (V i)) (w : I → ℕ → Λ → ℝ) : Prop where
  pos : 0 < D
  nonneg : 0 ≤ θ
  box : ∀ᶠ i in l, 𝔹.IsBox (b i) (B i) (w i)
  deep : Tendsto b l atTop
  generic : ∀ g ∈ 𝔹.G, Tendsto (fun i => b i * (B i).top 𝔹.y g) l (𝓝 0)
  thick : ∀ᶠ i in l, 𝔹.Below (b i) θ ((b i : ℝ) • w i) (D • fun c => m (min c (b i)))

end FormsAsCovers.Bound.Flat.Band

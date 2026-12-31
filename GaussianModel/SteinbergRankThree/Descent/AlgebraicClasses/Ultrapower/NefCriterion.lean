import GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory

namespace SteinbergRankThree.Descent.Ultra
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Variety Family Riemann

attribute [local irreducible] Family.vol Family.hull Family.inter

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {W G Y S L : ℕ → Sys Ω} {X Z : Sys Ω} {u : ℕ → ℕ} {H ζ ξ : V.Cl} {σ a b : ℝ}

def Chain (H ζ : V.Cl) (X : Sys Ω) : Prop :=
  ∀ ⦃Q S L : Sys Ω⦄, Q.Over V.const V.const → Splits V.const (X * Q) S L → H ⬝ V.chern S + ζ ⬝ V.chern L ≤ H ⬝ V.chern (X * Q)

variable {s : Submonoid (Sys Ω)} (often : ∀ η > 0, ∃ᶠ p in V.pads η, p.1 ∈ s) (nef : Nef H) (one : H ⬝ H = 1)
  (lim : ∀ η > 0, Tendsto (fun p => V.cls p.1) (V.pads η) (𝓝 (η • H))) (nef' : Nef ζ) (degree : H ⬝ ζ = 1) (chain : ∀ X ∈ s, Chain H ζ X)
include often nef one lim nef' degree chain

end SteinbergRankThree.Descent.Ultra

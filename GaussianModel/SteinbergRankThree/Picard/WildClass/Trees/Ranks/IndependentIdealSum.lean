import GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.PolynomialFunctions
import GaussianModel.SteinbergRankThree.Lamination.Diagonals.Weights
import GaussianModel.SteinbergRankThree.Lamination.Dimension.Main
import GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Splitting
import GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Main

noncomputable section

namespace SteinbergRankThree.Lam.Widths

open GaussianFoundations Maass RankTwoForms Half Finset Filter
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι κ : Type} [Fintype ι]
  (L : Label K (ι → Hs) (ι → Γ) (ι → G)) {ρ : σ → (ι → G) → (ι → Hs) → ℝ≥0} {r : κ → σ → (ι → G) → (ι → Hs) → ℝ≥0} {o w : ι → ℝ} {d : κ → ℕ}

def ideal (ρ : σ → (ι → G) → (ι → Hs) → ℝ≥0) (w : ι → ℝ) : L.Sub := L.T (.pi fun b => canonical (w b)) ((piWeight fun b => metric (w b)) * ρ)

def Independent (r : κ → σ → (ι → G) → (ι → Hs) → ℝ≥0) (d : κ → ℕ) : Prop := ∀ S E : Finset κ, (∀ c ∈ E, ∀ k ∈ S, k ≠ c ∧ d k ≤ d c) →
  ∀ᶠ w in atTop, ideal L (∏ k ∈ S, r k) w ⊓ ⨆ c ∈ E, ideal L (r c) w ≤ ⨆ c ∈ E, ideal L (r c * ∏ k ∈ S, r k) w

variable [DecidableEq ι]

abbrev net (b : ι) : Net (ι → Hs) (ι → Γ) (ι → G) := .eval (fun _ => Hs) (fun _ => Γ) (fun _ => G) b (polarisation.net G)

def Regular (o : ι → ℝ) (M : (ι → ℝ) → L.Sub) : Prop :=
  ∀ w : ι → ℝ, (∀ b, o b < w b) → ∀ b, ((net b).scalars L.toCuts).Regular fun v => M (w + Pi.single b (2 * v))

variable {L}

end SteinbergRankThree.Lam.Widths

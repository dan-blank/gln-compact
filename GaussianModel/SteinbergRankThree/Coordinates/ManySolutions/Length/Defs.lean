import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MarkedTests
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.Lattices

noncomputable section

namespace SteinbergRankThree.Coordinates.Many
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField Half Half.Coef Real Matrix
open Fintype (card)

attribute [-instance] NumberField.IsCMField.starRing

variable [Datum] {σ : Scale} {α : Type} [Finite α] {ι ι' κ κ' : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)]
  {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝕜 : Coef} {M C p : ℝ} (Y : α → K.Sub Unit) {b : Tests α κ ι} {c : Tests α ι ι}

def Length.Alike (b : Tests α κ ι) (c : Tests α κ' ι) : Prop :=
  ∀ᶠ i in σ.𝒰, ∀ a x t, (∀ r, ‖(b a i *ᵥ x) r‖ ≤ exp t) ↔ ∀ r, ‖(c a i *ᵥ x) r‖ ≤ exp t

@[irreducible] def length (M : ℝ) (b : Tests α κ ι) : ℝ := log ℓ * Length.cost Y fun a i =>
  ellPow (-(M / log ℓ)) i • Classical.epsilon (fun c : Tests α ι ι => (∀ a, Ordinary (c a)) ∧ Length.Alike b c) a i

namespace Length

def small (C : ℝ) (i : σ) : Cl := (ellPow (-(C / log ℓ)) i)⁻¹

end Length

end SteinbergRankThree.Coordinates.Many

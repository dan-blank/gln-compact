import GaussianModel.TensorProducts.IntersectionNumbers.Main
import GaussianModel.TensorProducts.Polarisation.QuadraticErrorBoundsCost.Defs

noncomputable section
namespace GaussianTensorProducts.WeilInequalityCycles
open Grand Grand.Limit Real Theory Finset Filter Number

variable {I P ι κ : Type} {n N : I → ℕ} [Fintype I] [DecidableEq I] [Setting I n P] {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ}
  {A : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ} {ρ v : ℝ} {q : ℕ} {R C : ι → ℝ} {𝒯 : Theory R P} {S : ι → Finset ℕ} {t : Bool → ι → ℝ}
  {φ : Bool → ι → ℝ → ℝ} {B : Bool → Slot n → ι → P → ℝ} {y : Bool → Slot n → ι → Cls P}

abbrev site (n : I → ℕ) (q : ℕ) (t : Bool → ι → ℝ) (i : ι) (a : Bool × Slot n) : ℝ := t a.1 i + a.2 * log q

def Rough (R : ι → ℝ) (a : ι → ℝ → ℝ) : Prop := ∃ K : ι → ℝ, Bounded R K ∧ ∀ i σ, |a i σ| ≤ 1 ∧ ∀ s, |a i s - a i σ| ≤ exp (K i) * |s - σ|

variable (F A ρ q C 𝒯 S t φ B y) in
structure Cycles : Prop where
  applies (σ) (j : Slot n) : letI α i := t σ i + j * log q; Applies 𝒯 F ρ α (fun i s => φ σ i (s - α i)) (B σ j) (fun i => strip ρ (α i)) (y σ j)
  band (σ) (j : Slot n) : Number.IsBand 𝒯 ρ (fun i => t σ i + j * log q) (B σ j)
  apart : ∀ᶠ ω in wide R, ∀ j k, NegligibleSize R fun i p => min (deep (S i) (ω i) (B true j i) p) (deep (S i) (ω i) (B false k i) p)
  square (σ i) : ‖deg (star (combine A q (y σ · i)) * combine A q (y σ · i))‖ ≤ C i
  sign : ∃ (L Q c : ι → ℝ) (x : Bool → Slot n → ι → Cls P), Bounded R Q ∧ (∀ i, 1 ≤ Q i) ∧ Bounded R c ∧ (∀ a i, exp (|site n q t i a| + 1) ≤ c i) ∧
    (∀ σ (j : Slot n), letI α i := t σ i + j * log q
      Applies 𝒯 F ρ α (fun i s => -2 * c i * (1 + exp (-s)) * φ σ i (s - α i)) (fun i => zs (S i)) (fun i => trunkStump q (c i)) (x σ j)) ∧
    ∀ᶠ ω in wide R, ∃ (st : ∀ i, Stumps P ρ (site n q t i) (L i) (S i) (Q i) (ω i)) (o e : Bool → Slot n → ι → Cls P),
      (∀ σ (j : Slot n), letI β i := t σ i + j * log q; letI Z := Applies 𝒯 F ρ β (fun i s => φ σ i (s - β i)) fun i => zs (S i)
        Normed R (fun i => whole (st i) q (c i) (σ, j)) ∧ Z (fun i => own (S i) (ω i) (strip ρ (β i))) (o σ j) ∧ Z (fun i => whole (st i) q (c i) (σ, j)) (e σ j)) ∧
      letI η σ i := combine A q fun j => y σ j i - o σ j i + e σ j i + x σ j i
      ∀ᶠ i in Polar.large R, ‖deg (star (η true i) * η false i)‖ ≤ C i + ‖deg (star (η true i) * η true i)‖ + ‖deg (star (η false i) * η false i)‖

end GaussianTensorProducts.WeilInequalityCycles

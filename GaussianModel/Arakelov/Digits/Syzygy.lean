import GaussianModel.Arakelov.Digits.ThickDiagonalResolution
import GaussianModel.Arakelov.Digits.DiagonalChains

noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
open MvPowerSeries (C monomial)

namespace Setup
variable {k J : Type} [CommRing k] {d l t c N : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] (S : Setup d X) (ω : S.square.ι) {a b g : X.G}

@[irreducible] def shift := (S.exists_shift ω).choose

@[simp] theorem shift_inr (r) : (S.shift ω).θ (S.inr ω r) = C (S.inr ω r) := by rw [shift]; exact (S.exists_shift ω).choose_spec.2 r

variable {S} {T : Fin (l + 1) → ℕ}

variable (S) in
structure Models (c : ℕ) (ω : S.square.ι) (T : Fin (l + 1) → ℕ) (K : ∀ n : ℕ+, Submodule (S.square.R ω) ((Fin l → S.F.V ((n : ℕ) • S.leg c)) → S.square.R ω)) : Prop where
  mem {n : ℕ+} {g b : X.G} {f : _} : S.High c g → S.High c b → S.F.Ker (T · * n) ((n : ℕ) • g) ((n : ℕ) • b) f → S.square.π ω ∘ f ∈ K n
  out : ∃ N : ℕ, ∀ {n : ℕ+} {g b} {f : _ → _}, S.High c g → S.High c b → (∀ z, f z ∈ (X.prod X).deg ((n : ℕ) • g, (n : ℕ) • b)) → S.square.π ω ∘ f ∈ K n →
    S.F.Ker (T · * n) ((n : ℕ) • (g + N • (S.𝒜.s ω.1).deg)) ((n : ℕ) • (b + N • (S.𝒜.s ω.2).deg)) ((S.square.s ω).val ^ (N * n) • f)

end Setup
end Arakelov.Digit

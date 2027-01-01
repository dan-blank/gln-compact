import GaussianModel.Arakelov.Digits.GlobalGeneration

attribute [local instance high] Pi.smul' Pi.module'
noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
open GaussianVarieties.Jets (evalFst)
variable {k I : Type} [CommRing k] {d : ℕ} {X : Variety k}

section
variable {h : X.G} {𝒜 : Atlas X h} {n : I → ℕ+} {V W : I → Type} [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V]

variable (n) in
structure Onto (f : ∀ i, Matrix (V i) (W i) X.A) (K : ∀ i, 𝒜.Sub (V i)) (N L : ∀ i, 𝒜.Sub (W i)) : Prop where
  le (i) : N i ≤ L i
  mem (i) : K i ≤ 𝒜.comap (f i) (L i)
  out (α) : ∃ s : ∀ i, _ →ₗ[𝒜.R α] _, Tidy (n ·) (s ·) ∧ ∀ i, ∀ y ∈ L i α, s i y ∈ K i α ∧ 𝒜.lin α (f i) (s i y) - y ∈ N i α

end

def second (φ : X.A →ₗ[k] k) : (X.prod X).A →ₗ[k] X.A := evalFst φ ∘ₗ turn.toLinearMap

@[simp] theorem second_left (φ : X.A →ₗ[k] k) (f a) : second φ (f * left a) = second φ f * a := by simp [second]

namespace Setup
variable [e : Standard X] [base : Base X d] (S : Setup d X)

section
variable {V W : Type} (α : S.𝒜.ι) (t : ℕ) (a b : X.G)

def tay : (V × S.F.V a → S.R α) →ₗ[S.R α] V × Mono d t → S.R α := .pi fun q => .proj q.2 ∘ₗ cut t ∘ₗ S.expand α a ∘ₗ .funLeft _ _ (q.1, ·)

def near (K : S.𝒜.Sub V) : S.𝒜.Sub (V × S.F.V a) := fun α => ((S.T α).jets t (K α)).comap (S.tay α t a)

variable {S α t a b} {K : S.𝒜.Sub V} {f : Matrix V W X.A}

variable [Fintype V]

end

variable {S} {n : I → ℕ+} {V W : I → Type} [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] {K : ∀ i, S.𝒜.Sub (V i)} {t : I → ℕ} {a b : I → X.G} {f : ∀ i, Matrix (V i) (W i) X.A}

variable {V : ℕ+ → Type} [∀ n, Fintype (V n)] [slim : CardHasFewDigits (fun n : ℕ+ => n) V] {E : ∀ n, S.𝒜.Sub (V n)} {a b : X.G} {t : ℕ}

end Setup
end Arakelov.Digit

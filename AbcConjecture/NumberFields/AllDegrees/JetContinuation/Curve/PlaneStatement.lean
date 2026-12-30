import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.CurveLawStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def orderWeight {σ : Type} [DecidableEq σ] (α γ : σ) (j : Fin n) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∧ x.2 = j then 1 else if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

def OneOrderStd : Prop := NearLimit → Continued.OrbitCongrAll →
  ForAllRules fun {p} _ _ {_} {n} ζ ξ κ => HasTransport ξ → IsFrameRule ζ ξ κ → HasWittAction ζ ξ κ →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (JetTheory.Kb p)), α ≠ γ → Unif (fun ω α => Z α ω) →
      ∃ c, IsPlaneCurve ξ κ Z (1 : Matrix A A (Witt p)) α γ (orderWeight α γ j) F c

def OneOrderTransport : Prop := NearLimit →
  ForAllRules fun {p} _ _ {_} {n} ζ ξ κ => HasTransport ξ → IsFrameRule ζ ξ κ →
    (∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (JetTheory.Kb p)), α ≠ γ → Unif (fun ω α => Z α ω) →
      ∃ c, IsPlaneCurve ξ κ Z (1 : Matrix A A (Witt p)) α γ (orderWeight α γ j) F c) →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → NameSampleSpace → ZMod (p ^ n))
      (w : Matrix σ A (Witt p)) (α γ : σ) (j : Fin n) (F : Finset (JetTheory.Kb p)), α ≠ γ →
      Unif (fun ω α => Z α ω) → IsFrame w → ∃ c, IsPlaneCurve ξ κ Z w α γ (orderWeight α γ j) F c

end AbcNumberFields.DegreeFree.Continued.Curve

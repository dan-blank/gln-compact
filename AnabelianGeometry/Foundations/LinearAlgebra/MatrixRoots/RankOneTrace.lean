import Mathlib
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace TracePowerCommute

open TruncatedWittModel

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem foldl_eq (M : Model W p Sg) (κ : ℕ) (u : List Sg) (B : Module.End (PowerQuotientRing W p κ) (M.A κ)) :
    u.foldl (fun B d => M.T d κ * B) B = M.ModelWordOperator κ u * B := by
  induction u generalizing B with
  | nil => simp [Model.ModelWordOperator]
  | cons d u ih =>
    simp only [List.foldl_cons, Model.ModelWordOperator]
    rw [ih, ih (M.T d κ * 1), mul_one, mul_assoc]

theorem tw_nil (M : Model W p Sg) (κ : ℕ) : M.ModelWordOperator κ [] = 1 := rfl

theorem tw_cons (M : Model W p Sg) (κ : ℕ) (d : Sg) (u : List Sg) :
    M.ModelWordOperator κ (d :: u) = M.ModelWordOperator κ u * M.T d κ := by
  simp only [Model.ModelWordOperator, List.foldl_cons]
  rw [foldl_eq, mul_one]
  rfl

theorem tw_append (M : Model W p Sg) (κ : ℕ) (a b : List Sg) :
    M.ModelWordOperator κ (a ++ b) = M.ModelWordOperator κ b * M.ModelWordOperator κ a := by
  simp only [Model.ModelWordOperator, List.foldl_append]
  rw [foldl_eq]
  rfl

theorem tw_L (M : Model W p Sg) (hT : ∀ d κ, ∀ x ∈ M.L κ, M.T d κ x ∈ M.L κ) (κ : ℕ) (u : List Sg) :
    ∀ x ∈ M.L κ, M.ModelWordOperator κ u x ∈ M.L κ := by
  induction u with
  | nil => intro x hx; simpa [tw_nil] using hx
  | cons d u ih =>
    intro x hx
    rw [tw_cons, Module.End.mul_apply]
    exact ih _ (hT d κ x hx)

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]

end TracePowerCommute
end G
end PadicSections

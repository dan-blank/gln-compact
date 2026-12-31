import Mathlib
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorAppend

open TruncatedWittModel

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem foldl_mul (X : Model W p Sg) (κ : ℕ) (u : List Sg) (B : Module.End (PowerQuotientRing W p κ) (X.A κ)) :
    u.foldl (fun B d => X.T d κ * B) B = X.ModelWordOperator κ u * B := by
  induction u generalizing B with
  | nil => simp [Model.ModelWordOperator]
  | cons d u ih =>
    show u.foldl (fun B d => X.T d κ * B) (X.T d κ * B) =
      (u.foldl (fun B d => X.T d κ * B) (X.T d κ * 1)) * B
    rw [ih, ih, mul_one, mul_assoc]

theorem tw_append (X : Model W p Sg) (κ : ℕ) (u v : List Sg) :
    X.ModelWordOperator κ (u ++ v) = X.ModelWordOperator κ v * X.ModelWordOperator κ u := by
  show (u ++ v).foldl (fun B d => X.T d κ * B) 1 = _
  rw [List.foldl_append, foldl_mul]
  rfl

theorem tw_nil (X : Model W p Sg) (κ : ℕ) : X.ModelWordOperator κ [] = 1 := rfl

theorem tw_cons (X : Model W p Sg) (κ : ℕ) (d : Sg) (u : List Sg) :
    X.ModelWordOperator κ (d :: u) = X.ModelWordOperator κ u * X.T d κ := by
  have h := tw_append X κ [d] u
  simp only [List.singleton_append] at h
  rw [h]
  congr 1

def down (X : Model W p Sg) : ∀ n : ℕ, X.A (n + 1) →+ X.A 1
  | 0 => AddMonoidHom.id _
  | n + 1 => (down X n).comp (X.ps (n + 1))

end WordOperatorAppend
end G
end PadicSections

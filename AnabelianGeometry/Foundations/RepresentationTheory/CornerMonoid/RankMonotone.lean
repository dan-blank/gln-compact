import Mathlib
import AnabelianGeometry.Foundations.Families.IdempotentTower.BasisInduction

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open TruncatedWittModel IdempotentCornerMaps

section
variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem lattice_foldl_mul_eq_foldl_one_mul (Md : Model W p Sg) (κ : ℕ) :
    ∀ (v : List Sg) (B : Module.End (PowerQuotientRing W p κ) (Md.A κ)),
      v.foldl (fun B d => Md.T d κ * B) B = v.foldl (fun B d => Md.T d κ * B) 1 * B := by
  intro v
  induction v with
  | nil => intro B; simp
  | cons d v ih =>
    intro B
    simp only [List.foldl_cons]
    rw [ih (Md.T d κ * B), ih (Md.T d κ * 1), mul_one, mul_assoc]

theorem lattice_wordOperator_append (Md : Model W p Sg) (κ : ℕ) (u v : List Sg) :
    Md.ModelWordOperator κ (u ++ v) = Md.ModelWordOperator κ v * Md.ModelWordOperator κ u := by
  unfold Model.ModelWordOperator
  rw [List.foldl_append, lattice_foldl_mul_eq_foldl_one_mul]

theorem wordOperator_mem_lattice₂ (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (κ : ℕ) (u : List Sg) :
    ∀ x ∈ Md.L κ, Md.ModelWordOperator κ u x ∈ Md.L κ := by
  induction u using List.reverseRecOn with
  | nil => intro x hx; simpa [Model.ModelWordOperator] using hx
  | append_singleton u d ih =>
    intro x hx
    rw [lattice_wordOperator_append, Module.End.mul_apply]
    have : Md.ModelWordOperator κ [d] = Md.T d κ := by simp [Model.ModelWordOperator]
    rw [this]
    exact hAx.2.1 d κ _ (ih x hx)

def LatticeWordOperator (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (κ : ℕ) (u : List Sg) :
    Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ :=
  (Md.ModelWordOperator κ u).restrict (wordOperator_mem_lattice₂ Md hAx κ u)

theorem latticeWordOperator_append (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (κ : ℕ) (u v : List Sg) :
    LatticeWordOperator Md hAx κ (u ++ v) = LatticeWordOperator Md hAx κ v * LatticeWordOperator Md hAx κ u := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  show Md.ModelWordOperator κ (u ++ v) x = Md.ModelWordOperator κ v (Md.ModelWordOperator κ u x)
  rw [lattice_wordOperator_append, Module.End.mul_apply]

end

end Hzk
end G
end PadicSections

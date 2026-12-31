import GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.InfinitesimalCharacterExtension
import GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Main

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Filter Topology
open Capelli (Mat Weights HasCharacter NonResonant leafForms)
open scoped MatrixGroups

variable {n N d : ℕ} {ht : Mat n → ℝ} {μ : Bool → Fin n → ℂ} {f : Weights n} {A : Weights n →ₗ[ℂ] Forms n}

def Fixes (γ : SL(n, ℂ)) (f : Weights n) : Prop := ∀ g, f (times g fun i j => γ i j) = f g

lemma Fixes.right {γ} (h : Fixes γ f) (a : Thom.IsNice d A) : right γ (A f) = A f :=
  a.equivariant γ (Thom.right_toForm γ fun x _ => (h x.1).symm)

lemma BoundedBy.nice (b : BoundedBy ht f) (m : IsModerate N ht) (a : Thom.IsNice d A) :
    Thom.Bdd (dom n) (fun γ : SL(n, ℂ) => ht fun i j => γ i j) fun γ => ⇑(right γ (A f)) := by
  have s := b.bdd m
  let t (γ : SL(n, ℂ)) : Weights n := .of _ (s.base.smooth γ)
  refine (a.bdd (f := t) (s.congr fun γ g h => Weights.of_apply h)).1.congr fun γ x _ => ?_
  rw [a.equivariant γ (f' := t γ) (Thom.right_toForm γ fun x hx => Weights.of_apply hx.2)]

theorem isInput_W [NeZero n] (m : IsModerate N ht) (c : HasCharacter μ f) (b : BoundedBy ht f) :
    IsInput ht μ (2 * (n - 1)) (Thom.W f) :=
  ⟨Thom.W_nice.leaf f, Thom.W_eigen c, Thom.W_nice.within f, b.nice m Thom.W_nice⟩

end FormsAsCovers.Infinity.Newton

import GaussianModel.FormsAsCovers.Correspondence.Recurrences.Main
import GaussianModel.FormsAsCovers.Correspondence.GraphAverage
import GaussianModel.FormsAsCovers.Period.Basic

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Close Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place DegOne)

variable {F : Type} [Field F] [NumberField F] {Y : GaussianFoundations.Flow} {Fr : DegOne F → Y} {A : Submodule ℝ (Y → ℝ)} {φ : Y → ℝ}

variable (A φ) in
def IsLimit : Prop := ∃ r, SupportedInSlab r φ ∧ ∀ ε > 0, ∃ ψ ∈ A, SupportedInSlab r ψ ∧ ∀ y, |ψ y - φ y| ≤ ε

variable (A) in
structure IsDense : Prop where
  profile {ψ : Y → ℝ} : ψ ∈ A → Continuous ψ ∧ HasCompactSupport ψ
  limit {φ : Y → ℝ} : Continuous φ → HasCompactSupport φ → IsLimit A φ

theorem supportedInSlab_add {r s : ℝ} {ψ} (h : SupportedInSlab r φ) (k : SupportedInSlab s ψ) : SupportedInSlab (max r s) (φ + ψ) := fun y l => by simp [h y (max_lt_iff.1 l).1, k y (max_lt_iff.1 l).2]

theorem IsLimit.add {ψ} (h : IsLimit A φ) (k : IsLimit A ψ) : IsLimit A (φ + ψ) :=
  let ⟨_, a, h⟩ := h; let ⟨_, b, k⟩ := k; ⟨_, supportedInSlab_add a b, fun _ p => let ⟨_, x, a, h⟩ := h _ (half_pos p); let ⟨_, y, b, k⟩ := k _ (half_pos p)
    ⟨_, add_mem x y, supportedInSlab_add a b, fun y => by dsimp; grw [add_sub_add_comm, abs_add_le, h, k, add_halves]⟩⟩

variable (R : Recurrence F)

variable (Fr φ) in
def Represents (σ : Y) : Prop := ∀ f, R.Holds Fr f → ∫ y, φ y * f y = f σ

variable (h : IsDense A) (cheb : IsChebotarev Fr) (lie : Y.Lie)
include h cheb lie

end FormsAsCovers.Summit.Fibres

import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.MatrixUpperBound

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations.Laurent QuaternionForms Submodule Topology
open scoped ENNReal

variable {R 𝔾 ι κ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Fintype ι] [Fintype κ] {Y : Geometry R} {C a t T r ρ δ δ' ε : ℝ} {s s' τ b : R}

theorem hasCopies : ∀ (g : 𝔖) {t : ℝ} {s : R}, s ∈ sec R t → g • s ∈ sec R t := fun g t s m => by
  obtain ⟨θ, c, u, -, e⟩ := CField.swaps_const g ∅ (fun _ => s) Set.countable_empty (by simp)
  obtain ⟨θ', inv⟩ := (Const.isUnit_coe (c := .mk θ c) |>.1 u).exists_right_inv
  simpa [e 0, mul_assoc, show θ * θ' = 1 from congrArg Const.val inv] using mul_const_mem (const_mul_mem c m) θ'.mem

variable (sym : Y.Symmetric 𝔾) (strong : Y.Strong 𝔾) (hom : Y.Uniform 𝔾 C) (ample : Y.Ample) (M : Y.Quotient)
include sym strong hom ample

end FormsAsCovers.Blur

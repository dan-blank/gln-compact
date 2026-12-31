import GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.ClosedExtension

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset Filter Topology
open Capelli (Mat leafForms)
open scoped MatrixGroups

variable {n k d : ℕ} {ht : Mat n → ℝ} {μ : Bool → Fin n → ℂ} {V : Forms n} {b : ℂ}

theorem Z_leaf (h : V ∈ leafForms n d) (j) : Z j V ∈ leafForms n d := ⟨made_isLeafForm (Z_made j) h.1, IsDegree.Z h.2 j⟩

variable {W : Forms n} {F : Point n → ExteriorFockSpace (Idx n)} (t : ∀ x, Tendsto (fun j => Z j W x) atTop (𝓝 (F x)))
include t

end FormsAsCovers.Infinity.Newton

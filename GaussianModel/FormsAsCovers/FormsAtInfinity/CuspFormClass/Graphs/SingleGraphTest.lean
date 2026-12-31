import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.PointClasses
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.Statement

namespace FormsAsCovers.Infinity.True.Single

open Tests Space Sheaves Filter Topology FormsAsCovers.Infinity.Norm Setup Near.Arch
open Near (Shallow Inherits)
open MvPolynomial (X)

variable {P ι : Type} {Y : Space P} {m n q : ℕ} {F : Setup Y} {Z : Y.Convex} {τ V V' W D C G S υ : P → ℝ} {a b c K : ℝ} {ζ ξ : ℕ → Tests.Poly P} {T : Sheaves P}

def Along (A : ι → Norm.Atlas n F.toFibre) (b : Finset ℂ) (δ : ℝ) (G : P → ℝ) : Prop :=
  ∀ p, 0 < G p → ∀ k, ∀ x ∈ (A k).Ω, (A k).At p x → ∃ c ∈ b, ‖detAt x - c‖ ≤ δ

def IsDeep (z υ V W S : P → ℝ) (l : ℕ) (G : P → ℝ) : Prop := ∀ p, 0 < G p → G p ≤ S p ∧ υ p < V p - z p ∧ l * z p < W p

end FormsAsCovers.Infinity.True.Single

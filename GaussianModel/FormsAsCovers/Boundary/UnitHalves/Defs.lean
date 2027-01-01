import GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.ConvexSupremum

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Entry Grand.Limit
variable {n : ℕ} {P : Type}

def fibre (c : Chain n) (N : ℕ) : ℝ := c.z + c.zp N

def Tiny (c : P → Chain n) (u : P → ℝ) : Prop := ∃ N ≠ 0, ∃ C, ∀ p, |u p| ≤ C * fibre (c p) N

export Infinity.Patch (HasUnits)

end FormsAsCovers.Boundary

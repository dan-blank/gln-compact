import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.GreenSeries
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.ClosedFormCombination
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.BaseCoordinates

namespace FormsAsCovers.Infinity.True.Single

open Tests Filter Topology Finset FormsAsCovers.Infinity.Norm Setup Near.Arch
open MvPolynomial (X)

variable {P ι : Type} {Y : Space P} {m : ℕ} {F : Setup Y} {Z : Y.Convex} {τ V V₀ W D u v : P → ℝ} {y₀ η R : ℝ} {g : F.coords} {ζ : ℕ → Tests.Poly P}

theorem IsFactor.mul (h : IsFactor Y F.z Z u) (k : IsFactor Y F.z Z v) (dom : Y.Dominates Z F.z) : IsFactor Y F.z Z (u * v) :=
  have e {g} := isFactor_iff (F := { F.toFibre with H := Z, dom }) (g := g); e.2 (mul_mem (e.1 h) (e.1 k))

end FormsAsCovers.Infinity.True.Single

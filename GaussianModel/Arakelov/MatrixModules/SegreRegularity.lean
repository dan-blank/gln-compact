import GaussianModel.Arakelov.GradedModules.KoszulEstimates

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Graded
open Finset Function Graded.Mod Layers
open QuaternionForms (Gauge)
open scoped ENNReal
variable {G A Λ σ : Type} [AddCommGroup G] [Ring A] [Ring Λ] [LinearOrder σ] [Fintype σ] {𝒜 : Graded G A} {r s t n : ℕ} (μ : Gauge Λ) {T : 𝒜.Mod Λ} {a : G} {ε : ℝ≥0∞}

namespace Axes
variable (x : 𝒜.Axes r) (y : 𝒜.Axes s)

def pairs : Fin ((r + 1) * s + r + 1) ≃ Fin (r + 1) × Fin (s + 1) := (finProdFinEquiv (m := r + 1) (n := s + 1)).symm

@[simps unit form] def prod : 𝒜.Axes ((r + 1) * s + r) :=
  ⟨⊤, x.unit + y.unit, trivial, fun k => x.form (pairs k).1 * y.form (pairs k).2, fun _ => 𝒜.mul_mem' (x.mem _) (y.mem _), fun _ f => (x.central _ f).mul_left (y.central _ f)⟩

def Divides (z : 𝒜.Axes t) (y : 𝒜.Axes s) : Prop := ∀ j, ∃ k, ∃ g ∈ 𝒜.deg (y.unit - z.unit), y.form j = z.form k * g

end Axes
end Arakelov.Graded

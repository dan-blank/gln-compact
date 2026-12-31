import GaussianModel.Foundations.Laurent.TwoVariables.VariableExchange

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function Filter Topology Eval

variable {F F' F'' : Type} [OpField F] [OpField F'] [OpField F''] {φ : F →ₒ F'} {s u : Scalar (Ser F')} {X : Ser (Ser F)} {x : F} {a b r : ℝ} {i j k l : ℤ}

protected theorem Scales.eval {ψ : Ser F' →ₒ Ser F''} {χ : F →ₒ F''} (c : Scales ψ r) (e : ∀ x, ψ (C (φ x)) = C (χ x)) (h : X ∈ plane F) :
    ψ (eval φ s u X) = eval χ (ψ.scalar s) (ψ.scalar u) X := by
  have := c.adic
  have p (s) : place (ψ.scalar s) = ψ.scalar (place s) := by
    have : 0 < ord (ψ.scalar s) ↔ 0 < ord s := by rw [← Int.cast_pos (R := ℝ), c.ord]; simp [c.pos]
    simp [place, this, apply_ite ψ.scalar]
  exact ((adic₂_eval φ s u).comp ψ).eq (adic₂_eval ..) h (by simp [e, p])

end GaussianFoundations.Laurent.Ser

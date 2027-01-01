import GaussianModel.FormsAsCovers.ShearedStability.Deformation
import GaussianModel.Ramanujan.Descent.GenericCuts

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ τ ρ : Stability D} {δ δ' t μ : D → ℝ} {a b β β' C : ℝ} {A B E : D}

theorem proj_top (σ : Stability D) (E : D) : σ.proj (π / 2) E = (σ.Z E).im := by simp [Stability.proj]

theorem rank_nonneg (h : InHeart σ E) : 0 ≤ rank σ E := rank_eq_proj σ ▸ σ.proj_nonneg h.mono

namespace IsShear

theorem refl (σ : Stability D) : IsShear σ σ (σ.proj (π / 2)) := ⟨fun _ => rfl, fun E => (proj_top σ E).symm, fun _ => .rfl⟩

variable (h : IsShear σ τ δ)
include h

theorem symm : IsShear τ σ (σ.proj (π / 2)) := ⟨fun E => (h.re E).symm, (refl σ).im, fun E => (h.below E).symm⟩

theorem trans (k : IsShear τ ρ δ') : IsShear σ ρ δ' := ⟨fun E => (k.re E).trans (h.re E), k.im, fun E => (k.below E).trans (h.below E)⟩

end IsShear

namespace Steep

theorem mono (h : Steep σ δ β) (l : β' ≤ β) : Steep σ δ β' := fun E b => (mul_le_mul_of_nonneg_right l (σ.mass_nonneg E)).trans (h b.mono)

theorem add (h : Steep σ δ β) (p : 0 ≤ β) (k : IsTest σ t (β / 2)) : Steep σ (fun E => δ E + t E) (β / 2) :=
  fun E b => by linarith [h (E := E) b.mono, k.ge E]

end Steep
end FormsAsCovers.Shear

import GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.ClosedFormDecomposition
import GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Main

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Newton Thom Filter Topology
open FormsAsCovers.Infinity.Norm (Jet Atlas Setup Line Term)
open Capelli (Mat HasCharacter)

variable {P : Type} {Y : Tests.Space P} {n m : ℕ} {F : Setup Y} {y₀ : ℝ}

def IsGreen (A : Atlas n F.toFibre) (L : Line F) (D : P → ℝ) (m : ℕ) (w : Point n → Jet n) : Prop :=
  ∃ (J : Type) (_ : Countable J) (G : J → List (Term F (m + 1))) (c : J → ℝ), A.Expands L D G c w

section
variable {A : Atlas n F.toFibre} {L : Line F} {D : P → ℝ} {v w : Point n → Jet n}

theorem IsGreen.congr (h : IsGreen A L D m v) (e : ∀ x ∈ A.points D, v x = w x) : IsGreen A L D m w :=
  let ⟨J, i, G, c, h⟩ := h; ⟨J, i, G, c, h.1, h.2, fun x m => e x m ▸ h.3 x m⟩

theorem IsGreen.add (h : IsGreen A L D m v) (k : IsGreen A L D m w) : IsGreen A L D m (v + w) :=
  let ⟨_, _, _, _, h⟩ := h; let ⟨_, _, _, _, k⟩ := k; ⟨_, inferInstance, _, _, h.add k⟩

end

end FormsAsCovers.Infinity.Exact

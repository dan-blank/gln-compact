import GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Phase

noncomputable section
namespace FormsAsCovers.Summit.Finer
open Grand Grand.Chain FormsAsCovers.Graph FormsAsCovers.Tube MeasureTheory NumberField
open Infinity.Phase (inPhasePairs)

variable {n : ℕ} {w : ℝ} {c c' : Chain n}

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero n]

theorem graph_eq_zero {c : Chain (base n)} (z : c.val = 0) (σ) : graph c σ = 0 := not_not.1 fun k =>
  let ⟨g, _, _, s⟩ := FormsAsCovers.Graph.exists_frame (fun _ _ => by rw [z]; rfl) k; Square.not_stays_view z g s

end FormsAsCovers.Summit.Finer

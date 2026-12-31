import GaussianModel.FormsAsCovers.ShtukaGraph.Bands.Main
import GaussianModel.FormsAsCovers.ShtukaGraph.Measure.PairSymmetries
import GaussianModel.FormsAsCovers.SheafTests.Tubes.Main

namespace FormsAsCovers.Graph
open Grand Grand.𝔸 NumberField Tube Real
variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

variable (n) in
def tropical : Set (Pair n) := {p | Tropical p.chain (graph p.det)}

variable [IsGauss (Fld n)]

theorem mapsTo_move (g h e) : Set.MapsTo (Pair.move g h e) (tropical n) (tropical n) := by
  intro p t k m s
  obtain ⟨k, rfl⟩ := mul_left_surjective g.1 k
  rw [Pair.move_chain, view_smul] at s ⊢
  rw [show position (g.1 * k) = position k + position h.1 by simp [position, e, log_mul, (absDet_pos _).ne'], Pair.move_det, graph_smul p.det_fixed h.2]
  exact t k ((mul_mem_cancel_left g.2).1 m) s

end FormsAsCovers.Graph

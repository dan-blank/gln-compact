import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.ApproximateMatching
import GaussianModel.AllRanks.Transport.Matching
import GaussianModel.AllRanks.Transport.GenericPoints

noncomputable section

namespace FormsAsCovers.Sheaf.Pigeon

open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Grand.Transport Finset
open scoped Polynomial

variable {Ω c β Φ : Type} [OpField Ω] [Fintype c] [Fintype β] {C C' : (lin Ω).Sub c} {D : β × c → Ω} {S T : Set Site} {R : ℕ} {δ η θ : ℝ}

variable (C D) in
def lift : (lin Ω).Sub (β × c) := (diag fun u => toOp Ω (D u)).image (C.map (.pull Prod.snd))

end FormsAsCovers.Sheaf.Pigeon

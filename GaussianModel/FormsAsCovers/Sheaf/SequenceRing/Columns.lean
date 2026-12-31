import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.Tower
import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.ApproximateGraph
import GaussianModel.FormsAsCovers.Sheaf.Roof.Defs

noncomputable section

namespace FormsAsCovers.Sheaf

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Filter Topology FormsAsCovers.Sheaf.Ring
open Grand.Toric (seg)

namespace Tower

variable {I G β : Type} [AddCommGroup G] [Module ℚ G] [Fintype β] (T : Tower I G) {J : ℕ}

structure Base where
  B (i) : Subalgebra ℚ (T.Y i).Lim
  const (i) (c : UltraPower T.K late) : emb _ _ c ∈ B i
  unit (i) (q : ℚ) : (T.Y i).unit (q • T.φ i) ∈ B i
  H : G
  nonneg (i) : 0 ≤ T.deg i H
  le (i) : T.deg i H ≤ T.deg i T.H

abbrev whole : T.Base := ⟨fun _ => ⊤, by simp, by simp, T.H, T.H_nonneg, fun _ => le_rfl⟩

variable {T} (𝔹 : T.Base) (s : β → T.Seq)

variable {𝔹 s}

end Tower

end FormsAsCovers.Sheaf

import GaussianModel.LanglandsGroup.HardSubspaces.Separating
import GaussianModel.MaassForms.HardSubspace.Main

namespace LanglandsGroupTheory.Hard
open GaussianFoundations GaussianFoundations.Integers Maass Filter
open Maass.HardSubspace₂ (Separating)

variable {L L' : Lin} [World L] [World L']

theorem of_fields {τ} (W : AllFields τ L) (sep : Separating (Neutral : Class L)) : Hard (constants L) :=
  of_separating sep (hasPackings le_rfl) (Maass.HardSubspace₂.halves W.rat)

theorem extend (h : Hard (constants L)) (φ : Ext L L') : Hard (constants L') := h.map (φ.toFieldEmbedding.toPartialFieldEmb _) le_rfl fun _ _ _ => φ.neutral_iff.2

end LanglandsGroupTheory.Hard

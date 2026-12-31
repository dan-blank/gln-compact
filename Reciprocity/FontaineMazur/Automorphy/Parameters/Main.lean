import Reciprocity.FontaineMazur.Automorphy.Parameters.Tempered
import Reciprocity.FontaineMazur.Automorphy.Parameters.Conductor
import Reciprocity.FontaineMazur.Automorphy.Parameters.Artin
import Reciprocity.FontaineMazur.Automorphy.Parameters.EllipticCurves

open FontaineMazurTheory.Local.Parameters

namespace FontaineMazurTheory.Automorphy.Parameters

variable [Correspondence]

theorem pairs : ∀ P ∈ cuspidal, ∀ Q ∈ cuspidal, ∃ N, (P.tensor Q).HasEquation N := fun P mem Q mem' => by
  obtain ⟨R, sum, same, -⟩ := exists_product mem mem'
  simpa only [Parameter.HasEquation, same] using exists_hasEquation sum

theorem isLocalLanglands [Modularity] : IsLocalLanglands cuspidal :=
  ⟨⟨fun _ => isBounded_of_mem, pairs, standard, artin, curves⟩, exists_isOf⟩

end FontaineMazurTheory.Automorphy.Parameters

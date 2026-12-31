import Motives.AbelianVarieties.Shtukas.Abelian.Main
import Motives.AbelianVarieties.Shtukas.Positivity.Main
import Motives.AbelianVarieties.Model.Main
import Motives.AbelianVarieties.Shtukas.Positivity.Cover.RestrictionTheorem

namespace AbelianMotives
open ShtukaTheory

theorem modelExists_of_comparison (h : ModelBaseHypothesis) : ModelExists := by
  obtain ⟨B⟩ := h
  obtain ⟨S, 𝒲, I, -, scaling, -, counts⟩ := B.exists_placeSystem_scaling_counts (P := fun _ => True) (.of_forall fun _ => trivial)
  exact ⟨𝒲, scaling, counts, Positive.Cover.covered B I⟩

end AbelianMotives

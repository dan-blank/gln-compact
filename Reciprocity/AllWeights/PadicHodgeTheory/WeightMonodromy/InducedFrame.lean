import Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Block

noncomputable section

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.CMFields.Above

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Exists

variable {n m ι : Type} [Fintype n] [DecidableEq n]

section

variable {G k : Type} [Group G] [Field k] {H : Subgroup G} {M : G → Matrix n n k} [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] (h : IsExtended H M)

theorem into_one_mul {g : G} (mem : g ∈ H) : into H M 1 * M g = h.induced g * into H M 1 := by
  simpa only [inv_one, one_mul, mul_one] using (h.induced_mul_into (g := g) (x := 1) (by simpa using mem)).symm

end

end Exists

end ReciprocityAllWeights.EtaleCohomologyOfVarieties

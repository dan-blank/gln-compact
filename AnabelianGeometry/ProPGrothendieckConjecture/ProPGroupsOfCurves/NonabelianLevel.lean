import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.ReductionToCurves
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.DiscreteValuationCase
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.DecompositionGroup
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.PlacesOverRationalPoint
import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.CharacterTrivialOnInertia
import AnabelianGeometry.ProPGrothendieckConjecture.LineCharacters.PlacesOfLine
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Main
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.NumberFieldCase
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LargestProPQuotient
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part03

noncomputable section
namespace ProPGrothendieck.ProPGroupsOfCurves
open IntermediateField ProPGrothendieck.OpenImageReduction
theorem mem_valuationSubring_iff_map_mem {Ω : Type} [Field Ω] (V : ValuationSubring Ω) (s : Ω →+* Ω) (h : ∀ x ∈ V, V.valuation (s x - x) < 1) (z : Ω) : z ∈ V ↔ s z ∈ V := by
  have nu : ∀ z, V.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ V := fun z => by rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  refine ⟨fun hz => sub_add_cancel (s z) z ▸ add_mem ((V.valuation_le_one_iff _).1 (h z hz).le) hz, fun hz => by_contra fun hn => ?_⟩
  have h1 : V.valuation z⁻¹ < 1 := (nu _).2 (.inr (by rwa [inv_inv]))
  have h2 := V.valuation.map_add_lt (h _ ((V.valuation_le_one_iff _).1 h1.le)) h1
  rw [sub_add_cancel, nu, map_inv₀, inv_inv] at h2
  exact h2.elim (fun e => hn ((by simpa using e : z = 0) ▸ zero_mem V)) (· hz)
end ProPGrothendieck.ProPGroupsOfCurves

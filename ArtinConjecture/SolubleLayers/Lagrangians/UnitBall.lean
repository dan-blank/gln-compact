import ArtinConjecture.SolubleLayers.Algebra.Analysis.Ultrapower
namespace ArtinSoluble.T
open Filter Ultra
variable (F : Type) [NormedField F] [IsUltrametricDist F]
noncomputable def Ball : ValuationSubring F := (NormedField.valuation (K := F)).valuationSubring
variable {F}
lemma mem_ball {x : F} : x ∈ Ball F ↔ ‖x‖ ≤ 1 := Iff.rfl
lemma Ball.norm_le (x : Ball F) : ‖(x : F)‖ ≤ 1 := x.2
lemma Ball.dvd_iff {x y : Ball F} : x ∣ y ↔ ‖(y : F)‖ ≤ ‖(x : F)‖ :=
  (Valuation.valuationSubring.integers (NormedField.valuation (K := F))).dvd_iff_le
lemma Ball.isUnit_iff {x : Ball F} : IsUnit x ↔ ‖(x : F)‖ = 1 := by
  rw [isUnit_iff_dvd_one, Ball.dvd_iff, le_antisymm_iff]; simp [Ball.norm_le x]
lemma Ball.mem_max {x : Ball F} : x ∈ IsLocalRing.maximalIdeal _ ↔ ‖(x : F)‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ball.isUnit_iff, (Ball.norm_le x).lt_iff_ne]
end ArtinSoluble.T

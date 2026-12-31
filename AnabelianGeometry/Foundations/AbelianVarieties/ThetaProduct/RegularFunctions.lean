import Mathlib
import AnabelianGeometry.Foundations.Valuations.PlaceExtension.CompositeSpecialization

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace RegularFunctionClosure

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem regular_const₂ (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) (d : T.M → Ω) (c : Ω) (hc : c ∈ L) :
    T.IsRationalPeriodicFunction L d (fun _ => c) := by
  refine ⟨fun X _ => ⟨(le_sup_left : L ≤ L ⊔ T.fl X) hc, fun _ _ => rfl, fun σ hσ => (hσ c hc).symm⟩,
    fun s X hs _ => hs c hc⟩

theorem regular_mul₂ (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) {d g g' : T.M → Ω} (r : T.IsRationalPeriodicFunction L d g)
    (r' : T.IsRationalPeriodicFunction L d g') : T.IsRationalPeriodicFunction L d (fun X => g X * g' X) := by
  refine ⟨fun X hX => ⟨IntermediateField.mul_mem _ (r.1 X hX).1 (r'.1 X hX).1, fun y hy => ?_,
    fun σ hσ => ?_⟩, fun s X hs hd => SpecializationComposition.to_mul s (r.2 s X hs hd) (r'.2 s X hs hd)⟩
  · simp only [(r.1 X hX).2.1 y hy, (r'.1 X hX).2.1 y hy]
  · simp only [(r.1 X hX).2.2 σ hσ, (r'.1 X hX).2.2 σ hσ, map_mul]

end RegularFunctionClosure

end PadicSections.G.ThetaVarieties

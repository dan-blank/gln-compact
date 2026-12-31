import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.Lemmas
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.PadicLogarithm
import AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Part15

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
theorem continuous_rs₂ (L : IntermediateField K Ω) [FiniteDimensional K L] : Continuous (rs L) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff K Ω s).1 hs
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  have : FiniteDimensional K (IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E)) := inferInstanceAs (FiniteDimensional K ↥(L ⊔ E))
  refine ⟨IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E), Module.Finite.of_restrictScalars_finite K _ _, fun g hg => hs ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x ((le_sup_right : E ≤ L ⊔ E) hx)
variable {L : IntermediateField K Ω} [IsGalois K L]
variable [NumberField K]
variable [IsAlgClosure K Ω]
omit [IsGalois K L] in
theorem frobeniusData_unique_of_coprime {A : Type} [CommGroup A] {m : ℕ} {ψ : (Ω ≃ₐ[K] Ω) →* A} {d d'} (h : Fd m ψ d) (h' : Fd m ψ d') {I} (c : IsNonzeroCoprimeIdeal m I) : om d I = om d' I := idealExtension_congr_of_coprime d d' (fun q a b => by
  obtain ⟨w, e, rfl⟩ := gal_over K Ω q
  obtain ⟨g, f⟩ := exists_frobenius_of_isMaximal (K := K) w e
  exact (h g w e (by simpa using b) f).trans (h' g w e (by simpa using b) f).symm) I c
end ProPGrothendieck.NumberFieldCase₂

import Mathlib
import AnabelianGeometry.Foundations.Assembly.FrobeniusModels.ModelExistence

noncomputable section

namespace PadicSections
namespace G
namespace DedekindCoordinateRing

open KummerReductionSourceData

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem frac (y th : K) (Fs : Finset k) (htop : IntermediateField.adjoin k {y, th} = ⊤) :
    IsFractionRing (Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th}) K := by
  refine IsFractionRing.of_field _ K fun z => ?_
  have hz : z ∈ IntermediateField.adjoin k {y, th} := htop ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  have hsub : Algebra.adjoin k ({y, th} : Set K) ≤ Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th} :=
    Algebra.adjoin_mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
  exact ⟨⟨r, hsub hr⟩, ⟨s, hsub hs⟩, rfl⟩

instance dimY (y : K) : Ring.DimensionLEOne (Algebra.adjoin k ({y} : Set K)) := by
  have hs : Function.Surjective (Polynomial.aeval (R := k)
      (⟨y, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k ({y} : Set K))) := by
    intro z
    obtain ⟨q, hq⟩ : (z : K) ∈ (Polynomial.aeval (R := k) y).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact z.2
    refine ⟨q, Subtype.ext ?_⟩
    rw [← hq, ← Subalgebra.coe_val, ← Polynomial.aeval_algHom_apply]; rfl
  have : IsPrincipalIdealRing (Algebra.adjoin k ({y} : Set K)) :=
    IsPrincipalIdealRing.of_surjective (Polynomial.aeval _).toRingHom hs
  infer_instance

end DedekindCoordinateRing
end G
end PadicSections

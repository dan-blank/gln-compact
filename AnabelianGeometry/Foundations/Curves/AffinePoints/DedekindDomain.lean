import Mathlib
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing

noncomputable section

namespace PadicSections
namespace G
namespace DedekindCoordinateRing

open KummerReductionSourceData

variable {k K : Type} [Field k] [Field K] [Algebra k K]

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

import Mathlib
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.Curves.ReductionDescent.ContractionProper

noncomputable section

namespace PadicSections
namespace G


theorem finite_valuationSubring_comap_eq_of_isGalois (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (V : ValuationSubring K) :
    {W : ValuationSubring L | W.comap (algebraMap K L) = V}.Finite := by
  rcases Set.eq_empty_or_nonempty {W : ValuationSubring L | W.comap (algebraMap K L) = V} with h | ⟨W₀, hW₀⟩
  · rw [h]; exact Set.finite_empty
  let f : (L ≃ₐ[K] L) → ValuationSubring L := fun σ => W₀.comap (σ.symm : L →+* L)
  refine (Set.finite_range f).subset ?_
  intro W hW
  have htr : ∀ a : K, algebraMap K L a ∈ W₀ ↔ algebraMap K L a ∈ W := by
    intro a
    have h1 : a ∈ W₀.comap (algebraMap K L) ↔ a ∈ W.comap (algebraMap K L) := by
      rw [hW₀, (hW : W.comap (algebraMap K L) = V)]
    simpa [ValuationSubring.mem_comap] using h1
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main K L inferInstance W₀ W htr
  refine ⟨σ, ?_⟩
  ext x
  change σ.symm x ∈ W₀ ↔ x ∈ W
  rw [← hσ (σ.symm x)]
  simp

end G
end PadicSections

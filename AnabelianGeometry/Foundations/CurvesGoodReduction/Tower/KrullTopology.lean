import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.Defs

noncomputable section

open Topology Filter

namespace PadicSections
namespace V

def KrullTopologyCompact : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [Algebra K M], Algebra.IsAlgebraic K M →
    CompactSpace (M ≃ₐ[K] M)

section Krull
variable {K M : Type} [Field K] [Field M] [Algebra K M]

theorem TowTop_nhds (halg : Algebra.IsAlgebraic K M) (U : Set (M ≃ₐ[K] M)) :
    U ∈ 𝓝 (1 : M ≃ₐ[K] M) ↔ ∃ A : Finset M, {σ : M ≃ₐ[K] M | ∀ a ∈ A, σ a = a} ⊆ U := by
  classical
  rw [krullTopology_mem_nhds_one_iff]
  constructor
  · rintro ⟨E', hfin, hE'⟩
    let b := Module.finBasis K E'
    refine ⟨Finset.univ.image (fun i => (b i : M)), fun σ hσ => hE' ?_⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    have key : σ.toLinearMap.comp E'.val.toLinearMap = E'.val.toLinearMap := by
      refine b.ext fun i => ?_
      exact hσ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    intro x hx
    exact LinearMap.congr_fun key ⟨x, hx⟩
  · rintro ⟨A, hA⟩
    refine ⟨IntermediateField.adjoin K (A : Set M), ?_, fun σ hσ => hA fun a ha => ?_⟩
    · exact IntermediateField.finiteDimensional_adjoin fun x _ => (halg.isAlgebraic x).isIntegral
    · rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ
      exact hσ a (IntermediateField.subset_adjoin K _ ha)

theorem TowTop_lcClosed {X Y : Type} [TopologicalSpace X] {f : X → Y} (hf : IsLocallyConstant f)
    (S : Set Y) : IsClosed (f ⁻¹' S) := by
  rw [← isOpen_compl_iff, ← Set.preimage_compl]
  exact hf _

end Krull

section Tow
variable {L FL F E : Type} [Field L] [Field FL] [Field F] [Field E] [Algebra L FL]
  [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E] {p : ℕ}

abbrev TowTop_alg : Algebra FL (TowerField₂ L F E p) :=
  ((algebraMap F (TowerField₂ L F E p)).comp (algebraMap FL F)).toAlgebra

attribute [local instance 10] TowTop_alg

end Tow

attribute [local instance 10] TowTop_alg

end V
end PadicSections

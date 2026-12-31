import AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.Statements
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.FixedField
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Statements
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.UniqueExtensionToRoot
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.RootsOfUnity

noncomputable section

open Polynomial Pointwise

namespace PadicSections
namespace K
namespace ClosedStabilizerSeparation

open S3SpecCut

theorem stab_closed {F M : Type} [Field F] [Field M] [Algebra F M] [IsGalois F M]
    (U : ValuationSubring M) : IsClosed ((S3Stab F M U : Subgroup (M ≃ₐ[F] M)) : Set (M ≃ₐ[F] M)) := by
  have e : ((S3Stab F M U : Subgroup (M ≃ₐ[F] M)) : Set (M ≃ₐ[F] M)) =
      ⋂ a : M, {σ : M ≃ₐ[F] M | σ a ∈ U ↔ a ∈ U} := by
    ext σ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [e]
  apply isClosed_iInter
  intro a
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  let K := IntermediateField.adjoin F ({a} : Set M)
  have : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional (IsGalois.integral F a)
  have hK : IsOpen (K.fixingSubgroup : Set (M ≃ₐ[F] M)) := K.fixingSubgroup_isOpen
  refine ⟨σ • (K.fixingSubgroup : Set (M ≃ₐ[F] M)), ?_, hK.leftCoset σ,
    ⟨1, K.fixingSubgroup.one_mem, by simp⟩⟩
  intro τ hτ
  rw [mem_leftCoset_iff] at hτ
  have hfix : (σ⁻¹ * τ) a = a :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ a (IntermediateField.mem_adjoin_simple_self F a)
  have hτa : τ a = σ a := by
    rw [AlgEquiv.mul_apply] at hfix
    have h2 := congrArg σ hfix
    rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h2
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hσ ⊢
  rwa [hτa]

end ClosedStabilizerSeparation
end K
end PadicSections

end

import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.GaloisAction

open Finset Matrix NumberField
noncomputable section
namespace HeightLimitLattices
open MumfordTateTateForms Dat

theorem Dat.places {K : IntermediateField ℚ ℂ} (hI : Complex.I ∈ K) (L : IntermediateField K ℂ) :
    Places fun p : L ≃ₐ[K] L => (L.val.toRingHom.comp p.toAlgHom.toRingHom : L →+* ℂ) := by
  have hi : ∀ p : L ≃ₐ[K] L, (L.val.toRingHom.comp p.toAlgHom.toRingHom) (algebraMap K L ⟨_, hI⟩) = Complex.I :=
    fun p => congrArg Subtype.val (p.commutes ⟨_, hI⟩)
  have hc : ∀ p q : L ≃ₐ[K] L, ComplexEmbedding.conjugate (L.val.toRingHom.comp p.toAlgHom.toRingHom) ≠
      L.val.toRingHom.comp q.toAlgHom.toRingHom := fun p q h => by
    have := RingHom.congr_fun h (algebraMap K L ⟨_, hI⟩)
    rw [ComplexEmbedding.conjugate_coe_eq, hi, hi] at this
    have := congrArg Complex.im this
    norm_num at this
  refine ⟨fun p h => hc p p (ComplexEmbedding.isReal_iff.1 h), fun p q h => ?_⟩
  rcases InfinitePlace.mk_eq_iff.1 h with h | h
  · exact AlgEquiv.ext fun x => Subtype.ext (RingHom.congr_fun h x)
  · exact absurd h (hc p q)

end HeightLimitLattices

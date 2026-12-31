import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.InertiaConjugation
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ChangeOfConstants
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.CuspidalExtension
theorem exists_fixedField_of_isOpen₂ {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F] {M : IntermediateField k F} [Algebra.IsAlgebraic M F]
    (U : Subgroup (Ge M)) (o : IsOpen (U : Set (Ge M))) : ∃ Y : IntermediateField k F, M ≤ Y ∧ (∀ s, s ∈ U ↔ ∀ z ∈ Y, s.1 z = z) ∧ ∀ z, (∀ s ∈ U, s.1 z = z) → z ∈ Y := by
  have := isGalois_of_isAlgebraic₂ (M := M)
  let c : (F ≃ₐ[M] F) →* Ge M := (MonoidHom.id _).codRestrict _ algEquiv_mem_geometricGroup
  let W : ClosedSubgroup (F ≃ₐ[M] F) := ⟨U.comap c, (U.isClosed_of_isOpen o).preimage (continuous_id.subtype_mk algEquiv_mem_geometricGroup)⟩
  refine ⟨(fixedField W.1).restrictScalars k, fun z m => (fixedField W.1).algebraMap_mem ⟨z, m⟩, fun s => ?_, fun z h => (mem_fixedField_iff _ _).2 fun s m => h (c s) m⟩
  exact ((SetLike.ext_iff.1 (InfiniteGalois.fixingSubgroup_fixedField W) s.1).symm.trans (mem_fixingSubgroup_iff _ _))
end ProPGrothendieck.AbsoluteGenusZero

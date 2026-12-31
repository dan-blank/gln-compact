import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.FixedField

noncomputable section

open scoped Pointwise

namespace PadicSections
namespace K
namespace S3Base

variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E] (p : ℕ)

variable (Om) in
private def IsOpenNormalPPowerIndexOverStabilizers (V : Subgroup (E ≃ₐ[F] E)) : Prop :=
  V.Normal ∧ IsOpen (V : Set (E ≃ₐ[F] E)) ∧ (∀ W ∈ S3Over Om F E, S3Stab F E W ≤ V) ∧
    ∃ n : ℕ, V.index = p ^ n

private theorem sep [IsGalois F E] (H : Subgroup (E ≃ₐ[F] E))
    (hH : H.Normal ∧ IsClosed (H : Set (E ≃ₐ[F] E)) ∧
      (∀ W ∈ S3Over Om F E, S3Stab F E W ≤ H) ∧ IsProPQuotient p H)
    (σ : E ≃ₐ[F] E) (hσ : σ ∉ H) : ∃ V, IsOpenNormalPPowerIndexOverStabilizers Om p V ∧ H ≤ V ∧ σ ∉ V := by
  obtain ⟨hN, hC, hS, hP⟩ := hH
  let U : Set (E ≃ₐ[F] E) := (σ • (H : Set (E ≃ₐ[F] E)))ᶜ
  have UOpen : IsOpen U := ((Homeomorph.mulLeft σ).isClosedMap _ hC).isOpen_compl
  have einU : (1 : E ≃ₐ[F] E) ∈ U := by
    refine Set.mem_compl (fun ⟨l, hl, (hgl : σ * l = 1)⟩ ↦ ?_)
    rw [← inv_eq_iff_mul_eq_one] at hgl
    exact hσ (inv_mem_iff.mp (hgl ▸ hl))
  obtain ⟨L, hL⟩ :=
    (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois U).1 (UOpen.mem_nhds einU)
  have hNn : L.toIntermediateField.fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois L.toIntermediateField).2 L.isGalois
  have hNo : IsOpen (L.toIntermediateField.fixingSubgroup : Set (E ≃ₐ[F] E)) :=
    L.toIntermediateField.fixingSubgroup_isOpen
  have hVn : (L.toIntermediateField.fixingSubgroup ⊔ H).Normal := Subgroup.sup_normal _ _
  have hVo : IsOpen ((L.toIntermediateField.fixingSubgroup ⊔ H : Subgroup (E ≃ₐ[F] E)) :
      Set (E ≃ₐ[F] E)) := Subgroup.isOpen_mono le_sup_left hNo
  refine ⟨L.toIntermediateField.fixingSubgroup ⊔ H,
    ⟨hVn, hVo, fun W hW => (hS W hW).trans le_sup_right, hP _ hVn hVo le_sup_right⟩,
    le_sup_right, ?_⟩
  intro hmem
  rcases Subgroup.mem_sup_of_normal_left.mp hmem with ⟨y, hy, z, hz, hyz⟩
  rw [← eq_mul_inv_iff_mul_eq] at hyz
  exact hL (hyz ▸ hy) (mem_leftCoset σ (inv_mem_iff.mpr hz))

end S3Base
end K
end PadicSections

end

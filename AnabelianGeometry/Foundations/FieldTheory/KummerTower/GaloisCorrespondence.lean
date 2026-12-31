import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.FieldTheory.KummerTower.SeparableFixedField

noncomputable section

namespace PadicSections
namespace G

variable {L A : Type} [Field L] [Field A] [Algebra L A]

theorem fixing_le [IsAlgClosed A] [Algebra.IsAlgebraic L A]
    {U : Subgroup (A ≃ₐ[L] A)} (E : IntermediateField L A) [FiniteDimensional L E] [Normal L E]
    (hE : E.fixingSubgroup ≤ U) : (separableFixedField U).fixingSubgroup ≤ U := by
  have : IsAlgClosure L A := ⟨inferInstance, inferInstance⟩
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  let r := AlgEquiv.restrictNormalHom (F := L) (K₁ := A) E
  have hcomm : ∀ (g : A ≃ₐ[L] A) (y : E), ((r g y : E) : A) = g (y : A) := fun g y =>
    AlgEquiv.restrictNormal_commutes g E y
  have hrσ : r σ ∈ U.map r := by
    rw [← IntermediateField.fixingSubgroup_fixedField (U.map r)]
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hyU : ∀ u ∈ U, u (y : A) = y := by
      intro u hu
      have := (IntermediateField.mem_fixedField_iff _ _).1 hy (r u) ⟨u, hu, rfl⟩
      rw [← hcomm, this]
    obtain ⟨n, hn⟩ := pow_sep (L := L) (y : A)
    have hmem : (y : A) ^ ringExpChar L ^ n ∈ separableFixedField U := by
      rw [mem_sepFix]
      exact ⟨fun u hu => by rw [map_pow, hyU u hu], hn⟩
    have h1 := algEquiv_fixes_of_fixes_pow_expChar_pow σ (y : A) n (hσ _ hmem)
    apply Subtype.ext
    rw [hcomm, h1]
  obtain ⟨u, hu, hru⟩ := hrσ
  have hk : u⁻¹ * σ ∈ U := by
    apply hE
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h2 : r (u⁻¹ * σ) = 1 := by rw [map_mul, map_inv, hru, inv_mul_cancel]
    have := hcomm (u⁻¹ * σ) ⟨x, hx⟩
    rw [h2] at this
    exact this.symm
  have : σ = u * (u⁻¹ * σ) := by group
  rw [this]
  exact U.mul_mem hu hk

end G
end PadicSections

end

namespace PadicSections
namespace G

variable {L A : Type} [Field L] [Field A] [Algebra L A]

theorem separableFixedField_fd [IsAlgClosed A] [Algebra.IsAlgebraic L A]
    {U : Subgroup (A ≃ₐ[L] A)} (E : IntermediateField L A) [FiniteDimensional L E]
    (hE : E.fixingSubgroup ≤ U) : FiniteDimensional L (separableFixedField U) := by
  have h := separableFixedField_le E hE
  exact Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

theorem separableFixedField_galois [IsAlgClosed A] [Algebra.IsAlgebraic L A]
    {U : Subgroup (A ≃ₐ[L] A)} (hU : U.Normal) : IsGalois L (separableFixedField U) := by
  have : IsAlgClosure L A := ⟨inferInstance, inferInstance⟩
  rw [isGalois_iff]
  refine ⟨⟨fun x => CompatibilityTheory.IsSeparable.of_algHom (separableFixedField U).val
    ((mem_sepFix.1 x.2).2)⟩, ?_⟩
  rw [IntermediateField.normal_iff_forall_map_le']
  rintro σ _ ⟨x, hx0, rfl⟩
  have hx : x ∈ separableFixedField U := hx0
  show σ x ∈ separableFixedField U
  rw [mem_sepFix] at hx ⊢
  refine ⟨fun u hu => ?_, ?_⟩
  · have h1 : σ⁻¹ * u * σ ∈ U := by
      have := hU.conj_mem u hu σ⁻¹
      simpa using this
    have h2 := hx.1 _ h1
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h2
    have h3 := congrArg σ h2
    rw [show σ (σ⁻¹ (u (σ x))) = u (σ x) from AlgEquiv.apply_symm_apply σ _] at h3
    exact h3
  · show IsSeparable L (σ x)
    unfold IsSeparable
    rw [minpoly.algEquiv_eq]
    exact hx.2

end G
end PadicSections

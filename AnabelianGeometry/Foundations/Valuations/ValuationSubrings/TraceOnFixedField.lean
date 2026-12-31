import Mathlib
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G
namespace ValuationSubringFixedField

variable {L A : Type} [Field L] [Field A] [Algebra L A]

def mv {T : IntermediateField L A} (σ : T ≃ₐ[L] T) (W : ValuationSubring T) : ValuationSubring T :=
  W.comap σ.symm.toRingEquiv.toRingHom

theorem mv_mul {T : IntermediateField L A} (σ τ : T ≃ₐ[L] T) (W : ValuationSubring T) :
    mv (σ * τ) W = mv σ (mv τ W) := by
  ext x; exact Iff.rfl

theorem mv_one {T : IntermediateField L A} (W : ValuationSubring T) : mv (1 : T ≃ₐ[L] T) W = W := by
  ext x; exact Iff.rfl

theorem mv_inv {T : IntermediateField L A} (σ : T ≃ₐ[L] T) (W : ValuationSubring T) :
    mv σ⁻¹ (mv σ W) = W := by
  rw [← mv_mul, inv_mul_cancel, mv_one]

theorem le_of {T LY : IntermediateField L A} {H : Subgroup (T ≃ₐ[L] T)}
    (hLY : LY = (IntermediateField.fixedField H).map T.val) : LY ≤ T := by
  subst hLY
  rintro _ ⟨x, _, rfl⟩
  exact x.2

def res {T LY : IntermediateField L A} (hle : LY ≤ T) (W : ValuationSubring T) : ValuationSubring LY :=
  W.comap (IntermediateField.inclusion hle).toRingHom

theorem fix {T LY : IntermediateField L A} {H : Subgroup (T ≃ₐ[L] T)}
    (hLY : LY = (IntermediateField.fixedField H).map T.val) (hle : LY ≤ T) {h : T ≃ₐ[L] T} (hh : h ∈ H)
    (y : LY) : h (IntermediateField.inclusion hle y) = IntermediateField.inclusion hle y := by
  have hy : (y : A) ∈ (IntermediateField.fixedField H).map T.val := hLY ▸ y.2
  obtain ⟨x, hx, hxy⟩ := hy
  have he : IntermediateField.inclusion hle y = x := Subtype.ext hxy.symm
  rw [he]
  exact hx ⟨h, hh⟩

theorem res_surj {T LY : IntermediateField L A} (hle : LY ≤ T) (V : ValuationSubring LY) :
    ∃ W : ValuationSubring T, res hle W = V :=
  exists_valuationSubring_comap_eq₆ (IntermediateField.inclusion hle).toRingHom V

end ValuationSubringFixedField
end G
end PadicSections

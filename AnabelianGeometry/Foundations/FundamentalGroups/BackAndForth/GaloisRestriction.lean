import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace NormalSubfieldRestriction

variable {L A : Type} [Field L] [Field A] [Algebra L A] {E F : IntermediateField L A}

theorem keeps (hle : F ≤ E) [IsGalois L E] [Normal L F] (σ : E ≃ₐ[L] E) {y : A} (hy : y ∈ F) :
    ((σ ⟨y, hle hy⟩ : E) : A) ∈ F := by
  have hn : Normal L (IntermediateField.restrict hle) :=
    Normal.of_algEquiv (IntermediateField.restrictAlgEquiv hle)
  have hm := (IntermediateField.normal_iff_forall_map_le'.1 hn) σ
  have h1 : (⟨y, hle hy⟩ : E) ∈ IntermediateField.restrict hle :=
    (IntermediateField.mem_restrict hle _).2 hy
  exact (IntermediateField.mem_restrict hle _).1 (hm ((IntermediateField.mem_map _).2 ⟨_, h1, rfl⟩))

variable (hle : F ≤ E) [IsGalois L E] [Normal L F]

def resHom (σ : E ≃ₐ[L] E) : F →ₐ[L] F :=
  ((E.val.comp (σ : E →ₐ[L] E)).comp (IntermediateField.inclusion hle)).codRestrict F.toSubalgebra
    (fun y => keeps hle σ y.2)

def res : (E ≃ₐ[L] E) →* (F ≃ₐ[L] F) where
  toFun σ := AlgEquiv.ofAlgHom (resHom hle σ) (resHom hle σ.symm)
    (AlgHom.ext fun y => Subtype.ext (by
      show ((σ (σ.symm ⟨(y : A), hle y.2⟩) : E) : A) = y
      rw [AlgEquiv.apply_symm_apply]))
    (AlgHom.ext fun y => Subtype.ext (by
      show ((σ.symm (σ ⟨(y : A), hle y.2⟩) : E) : A) = y
      rw [AlgEquiv.symm_apply_apply]))
  map_one' := AlgEquiv.ext fun y => Subtype.ext rfl
  map_mul' σ τ := AlgEquiv.ext fun y => Subtype.ext rfl

theorem res_apply (σ : E ≃ₐ[L] E) (y : F) :
    ((res hle σ y : F) : A) = ((σ ⟨y, hle y.2⟩ : E) : A) := rfl

end NormalSubfieldRestriction
end G
end PadicSections

end

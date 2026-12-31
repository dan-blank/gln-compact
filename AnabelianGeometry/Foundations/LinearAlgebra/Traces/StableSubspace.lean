import Mathlib

namespace PadicSections
namespace G
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem trace_eq_trace_restrict_add_trace_mapQ (T : V →ₗ[K] V) (W : Submodule K V) (hT : ∀ x ∈ W, T x ∈ W) :
    LinearMap.trace K V T =
      LinearMap.trace K W (T.restrict hT) + LinearMap.trace K (V ⧸ W) (W.mapQ W T hT) := by
  obtain ⟨C, h⟩ := W.exists_isCompl
  set r : V →ₗ[K] W := W.projectionOnto C h with hr
  set s : V ⧸ W →ₗ[K] V := C.subtype ∘ₗ (W.quotientEquivOfIsCompl C h).toLinearMap with hs
  have hid : W.subtype ∘ₗ r + s ∘ₗ W.mkQ = LinearMap.id := by
    ext x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.mkQ_apply, LinearMap.id_apply, hr, hs, LinearEquiv.coe_coe,
      Submodule.quotientEquivOfIsCompl_apply_mk, Submodule.coe_projectionOnto_apply]
    exact Submodule.projection_add_projection_eq_self h x
  have h1 : r ∘ₗ (T ∘ₗ W.subtype) = T.restrict hT := by
    ext w
    simp only [LinearMap.comp_apply, LinearMap.coe_restrict_apply, Submodule.subtype_apply, hr,
      Submodule.coe_projectionOnto_apply, Submodule.projection_eq_self_iff]
    exact hT w w.2
  have h2 : W.mkQ ∘ₗ (T ∘ₗ s) = W.mapQ W T hT := by
    apply Submodule.linearMap_qext
    ext x
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, hs,
      LinearEquiv.coe_coe, Submodule.quotientEquivOfIsCompl_apply_mk, Submodule.subtype_apply,
      Submodule.coe_projectionOnto_apply]
    rw [Submodule.Quotient.eq, ← map_sub, Submodule.projection_eq_self_sub_projection h]
    apply hT
    simp [W.neg_mem (Submodule.projection_apply_mem h x)]
  calc LinearMap.trace K V T
      = LinearMap.trace K V (T ∘ₗ (W.subtype ∘ₗ r + s ∘ₗ W.mkQ)) := by
        rw [hid, LinearMap.comp_id]
    _ = LinearMap.trace K V ((T ∘ₗ W.subtype) ∘ₗ r) +
          LinearMap.trace K V ((T ∘ₗ s) ∘ₗ W.mkQ) := by
        rw [LinearMap.comp_add, map_add]; rfl
    _ = _ := by rw [LinearMap.trace_comp_comm' r (T ∘ₗ W.subtype),
          LinearMap.trace_comp_comm' W.mkQ (T ∘ₗ s), h1, h2]

end G
end PadicSections

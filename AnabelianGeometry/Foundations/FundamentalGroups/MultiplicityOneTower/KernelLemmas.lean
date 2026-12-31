import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

noncomputable section

namespace PadicSections
namespace G
namespace KernelFrattiniClosed

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
set_option linter.unusedSectionVars false
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem t2 [TotallyDisconnectedSpace E] : T2Space E := by infer_instance

def kc {K₁ K₂ : Subgroup E} (h : K₁ = K₂) : K₁ ≃ₜ* K₂ where
  toMulEquiv := MulEquiv.subgroupCongr h
  continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
  continuous_invFun := continuous_induced_rng.2 continuous_subtype_val

@[simp] theorem coe_subgroup_congr_apply {K₁ K₂ : Subgroup E} (h : K₁ = K₂) (x : K₁) : ((kc h x : K₂) : E) = x := rfl

@[simp] theorem coe_kc_symm_apply {K₁ K₂ : Subgroup E} (h : K₁ = K₂) (x : K₂) : (((kc h).symm x : K₁) : E) = x := rfl

theorem closure_map (φ : E ≃ₜ* H) (Z : Subgroup E) :
    Z.topologicalClosure.map φ.toMulEquiv.toMonoidHom = (Z.map φ.toMulEquiv.toMonoidHom).topologicalClosure := by
  apply SetLike.coe_injective
  rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe, Subgroup.coe_map]
  exact φ.toHomeomorph.image_closure (Z : Set E)

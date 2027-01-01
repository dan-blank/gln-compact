import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame

noncomputable section

namespace PadicSections
namespace G
namespace KernelFrattiniClosed

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem t2 [TotallyDisconnectedSpace E] : T2Space E := by infer_instance

def kc {K₁ K₂ : Subgroup E} (h : K₁ = K₂) : K₁ ≃ₜ* K₂ where
  toMulEquiv := MulEquiv.subgroupCongr h
  continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
  continuous_invFun := continuous_induced_rng.2 continuous_subtype_val

@[simp] theorem coe_subgroup_congr_apply {K₁ K₂ : Subgroup E} (h : K₁ = K₂) (x : K₁) : ((kc h x : K₂) : E) = x := rfl

@[simp] theorem coe_kc_symm_apply {K₁ K₂ : Subgroup E} (h : K₁ = K₂) (x : K₂) : (((kc h).symm x : K₁) : E) = x := rfl

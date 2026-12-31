import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.MatchedActionsStatement

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace Nf0SL2A

variable {G : Type} [Group G]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']

def kernelConjEquiv (π : E →* G) (e : E) : π.ker ≃ₜ* π.ker where
  toFun x := ⟨e * x * e⁻¹, by simp [MonoidHom.mem_ker, (MonoidHom.mem_ker).1 x.2]⟩
  invFun x := ⟨e⁻¹ * x * e, by simp [MonoidHom.mem_ker, (MonoidHom.mem_ker).1 x.2]⟩
  left_inv x := by ext; simp [mul_assoc]
  right_inv x := by ext; simp [mul_assoc]
  map_mul' x y := by ext; simp [mul_assoc]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const

@[simp] theorem kerConj_apply (π : E →* G) (e : E) (x : π.ker) : (kernelConjEquiv π e x : E) = e * x * e⁻¹ := rfl

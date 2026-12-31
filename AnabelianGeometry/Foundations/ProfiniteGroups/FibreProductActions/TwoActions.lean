import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.KernelConjugation

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace Nf0SL2B

open Nf0SL2A

variable {G : Type} [Group G]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']

def fib (π : E →* G) (π' : E' →* G) (K : Subgroup G) : Subgroup (E × E') where
  carrier := {p | π p.1 = π' p.2 ∧ π p.1 ∈ K}
  one_mem' := by simp [K.one_mem]
  mul_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨k1, k2⟩
    exact ⟨by simp [h1, k1], by simpa using K.mul_mem h2 k2⟩
  inv_mem' := by
    rintro a ⟨h1, h2⟩
    exact ⟨by simp [h1], by simpa using K.inv_mem h2⟩

def rr {π : E →* G} {π' : E' →* G} (be0 : π.ker ≃ₜ* π'.ker) (K : Subgroup G) (h : fib π π' K) :
    π'.ker ≃ₜ* π'.ker :=
  be0.symm.trans ((kernelConjEquiv π (h : E × E').1).trans be0)

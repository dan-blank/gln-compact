import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import ForMathlib.Algebra.Kronecker.Defs
import ForMathlib.Complements

noncomputable section

namespace Science.ChevalleyTensorSemisimple

variable {k G V T : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup T] [Module k T]

def coeffAlgebra (π : Representation k G V) : Subalgebra k (G → k) :=
  Algebra.adjoin k {f | ∃ (ξ : Module.Dual k V) (v : V), (f = fun g => ξ (π g v)) ∨ f = fun g => ξ (π g⁻¹ v)}

def HasCoeffsIn (ρ : Representation k G T) (A : Subalgebra k (G → k)) : Prop :=
  ∀ (ξ : Module.Dual k T) (t : T), (fun g => ξ (ρ g t)) ∈ A

theorem semisimple_iff {ρ : Representation k G T} : ρ.IsSemisimpleRepresentation ↔ ∀ W : Submodule k T,
    (∀ g, ∀ w ∈ W, ρ g w ∈ W) → ∃ W' : Submodule k T, (∀ g, ∀ w ∈ W', ρ g w ∈ W') ∧ IsCompl W W' := by
  have key (p q : Subrepresentation ρ) : IsCompl p q ↔ IsCompl p.toSubmodule q.toSubmodule := by
    simp only [isCompl_iff, disjoint_iff, codisjoint_iff, ← Subrepresentation.toSubmodule_injective.eq_iff]
    rfl
  refine ⟨fun h W hW => ?_, fun h => ⟨fun p => ?_⟩⟩
  · obtain ⟨q, hq⟩ := h.exists_isCompl ⟨W, hW⟩
    exact ⟨q.toSubmodule, q.apply_mem_toSubmodule, (key _ _).1 hq⟩
  · obtain ⟨C, hC, hc⟩ := h p.toSubmodule p.apply_mem_toSubmodule
    exact ⟨⟨C, hC⟩, (key _ _).2 hc⟩

variable {m : Type*} [Fintype m] [DecidableEq m]

def ofMatrix (σ : G →* Matrix m m k) : Representation k G (m → k) :=
  (Matrix.toLinAlgEquiv' (R := k) (n := m)).toMulEquiv.toMonoidHom.comp σ

end Science.ChevalleyTensorSemisimple

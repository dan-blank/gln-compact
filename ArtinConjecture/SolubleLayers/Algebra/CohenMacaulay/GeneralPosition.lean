import Mathlib
namespace ArtinSoluble.Transversal
open Filter

section group
variable {M : Type} [AddCommGroup M]

variable {R : Type} [CommRing R] [IsDomain R] [Module R M]

def sat (N : Submodule R M) : Submodule R M := (Submodule.torsion R (M ⧸ N)).comap N.mkQ

theorem mem_sat {N : Submodule R M} {a : M} : a ∈ sat N ↔ ∃ r : R, r ≠ 0 ∧ r • a ∈ N := by
  simp [sat, ← Submodule.Quotient.mk_smul]

theorem le_sat (N : Submodule R M) : N ≤ sat N := fun a ha => mem_sat.2 ⟨1, one_ne_zero, by simpa⟩

end group
end ArtinSoluble.Transversal

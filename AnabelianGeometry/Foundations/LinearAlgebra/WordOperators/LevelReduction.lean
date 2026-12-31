import Mathlib
import AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.RankOneTrace

noncomputable section

namespace PadicSections
namespace G
namespace PsiStableImage

open TruncatedWittModel

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

def psi (M : Model W p Sg) : (k : ℕ) → M.A (k + 1) →+ M.A 1
  | 0 => AddMonoidHom.id _
  | k + 1 => (psi M k).comp (M.ps (k + 1))

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]

theorem mem_stab (f : Module.End R N) (L : Submodule R N) (v : N) (hv : v ∈ L) (hf : f v = v) :
    v ∈ StabOn f L := by
  have hp : ∀ m : ℕ, (f ^ m) v = v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, hf]
  unfold StabOn
  rw [Submodule.mem_iInf]
  intro m
  exact ⟨v, hv, hp m⟩

end PsiStableImage
end G
end PadicSections

import GaussianModel.Foundations.Nullstellensatz.Gates.GroupAlgebra
import GaussianModel.Foundations.Nullstellensatz.Gates.Determinant

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Gates
open Equiv Filter Finsupp Existence.Model
open scoped ComplexOrder

variable {R : Type} [Field R] {γ δ : Aut R} {π σ : Perm Pt} {S T : Set Site} {a b c : Big R} {p q : Pt}

structure Triangular (γ : Aut R) (π : Perm Pt) : Prop where
  level (p : Pt) : (π p).2 = p.2
  diag (x : Pt →₀ R) (q : Pt) : (∀ p : Pt, p.2 < q.2 → x p = 0) → γ x (π q) = x q
  finite : ∀ᶠ q in cofinite, ∀ x, γ x (π q) = x q

namespace Triangular
variable (h : Triangular γ π)
include h

theorem mul (k : Triangular δ σ) : Triangular (γ * δ) (π * σ) := ⟨fun p => (h.level _).trans (k.level p), fun x q z =>
  (h.diag _ _ (σ.surjective.forall.2 fun p l => by
    rw [k.level, k.level] at l; exact (k.diag x p fun r m => z r (m.trans l)).trans (z p l))).trans (k.diag x q z),
  ((σ.injective.tendsto_cofinite.eventually h.finite).and k.finite).mono fun _ e x => (e.1 _).trans (e.2 x)⟩

theorem inv : Triangular γ⁻¹ π⁻¹ := by
  refine ⟨fun p => by simpa using (h.level (π.symm p)).symm, γ.surjective.forall.2 fun x => π.surjective.forall.2 fun q z => ?_,
    (π.symm.injective.tendsto_cofinite.eventually h.finite).mono fun _ e x => by simpa using (e (γ.symm x)).symm⟩
  have (l : Fin 3) : ∀ s, l < q.2 → x (s, l) = 0 := by
    induction l using WellFoundedLT.induction with | _ l ih
    exact fun s m => (h.diag x _ fun p k => ih p.2 k p.1 (k.trans m)).symm.trans (z _ (by simpa [h.level]))
  simpa using (h.diag x q fun p => this _ _).symm

end Triangular

end GaussianFoundations.Nullstellensatz.Gates

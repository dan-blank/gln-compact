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

theorem triangular_permute (h : ∀ p, (π p).2 = p.2) : Triangular (permute π : Aut R) π := ⟨h, by simp, by simp⟩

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

theorem apply_single (l : q.2 ≤ p.2) : γ (single p 1) (π q) = single p (1 : R) q := h.diag _ _ fun r m => single_eq_of_ne (by grind)

theorem exists_part {α β : Aut R} (a : Within S α) (b : Within Sᶜ β) (e : γ = α * β) : ∃ σ, Triangular α σ := by
  classical
  have keep {S} {α β : Aut R} (a : Within S α) (b : Within Sᶜ β) (e : γ = α * β) (p) (m : (π p).1 ∈ S) : p.1 ∈ S := by
    by_contra n
    have := h.apply_single (le_refl p.2)
    rw [e, a.apply_left b m, a.2 _ fun r m => single_eq_of_ne (by grind), single_eq_of_ne (by grind)] at this; simp at this
  have back (p : Pt) (m : p.1 ∈ S) : (π p).1 ∈ S := by_contra fun n => keep b (by simpa) (e.trans (a.commute b)) p n m
  let σ : Perm Pt := .ofSubtype (π.subtypePerm (p := (·.1 ∈ S)) fun p => ⟨keep a b e p, back p⟩)
  have k (q) : (σ q).2 = q.2 ∧ ∀ x, γ x (π q) = x q → α x (σ q) = x q := by
    by_cases m : q.1 ∈ S
    · rw [show σ q = π q from Perm.ofSubtype_apply_of_mem (a := q) _ m]
      exact ⟨h.level q, fun x => by rw [e, a.apply_left b (back q m)]; exact id⟩
    · rw [show σ q = q from Perm.ofSubtype_apply_of_not_mem _ m]; exact ⟨rfl, fun x _ => a.1 x q m⟩
  exact ⟨σ, fun q => (k q).1, fun x q z => (k q).2 x (h.diag x q z), h.finite.mono fun q z x => (k q).2 x (z x)⟩

end Triangular

variable (R) in
def tri : Subgroup (Big R) where
  carrier := {a | ∃ π, Triangular a.1 π ∧ a.2 = (permute π, 1)}
  one_mem' := ⟨1, by simpa using triangular_permute (R := R) (π := 1) fun _ => rfl, by simp; rfl⟩
  mul_mem' := fun ⟨_, h, e⟩ ⟨_, k, f⟩ => ⟨_, h.mul k, by simp [e, f, permute_mul]⟩
  inv_mem' := fun ⟨_, h, e⟩ => ⟨_, h.inv, by simp [e, permute_inv]⟩

open Classical in
def plain (a : Big R) : ℂ := if a.1 = 1 then 1 else 0

end GaussianFoundations.Nullstellensatz.Gates

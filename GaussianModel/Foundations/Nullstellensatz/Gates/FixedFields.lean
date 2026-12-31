import GaussianModel.Foundations.Nullstellensatz.Gates.Traces
import GaussianModel.Foundations.Nullstellensatz.Flat.Main
import GaussianModel.Foundations.Existence.Constants.Field
import GaussianModel.Foundations.Existence.VonNeumannAlgebra.Factor
import GaussianModel.Foundations.Existence.RationalFamilies.Embeddings

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Gates
open Equiv Galois Existence Existence.Model

variable {R N N' : Type} [Field R] [Hermitian N] [Hermitian N'] {S T : Set Site} {a b : Big R} {P P' H : Subgroup (Big R)} {φ φ' : Big R → ℂ}
  {u : Big R → N} {u' : Big R → N'} {g : Perm Site}

theorem Within.inter {γ : Aut R} (h : Within S γ) (k : Within T γ) : Within (S ∩ T) γ := by
  classical
  refine ⟨fun x p n => (not_and_or.1 n).elim (h.1 x p) (k.1 x p), fun x z => ?_⟩
  rw [← x.filter_add_filter_not (·.1 ∈ S), map_add, k.2 _ fun p m => by simpa [Finsupp.filter_apply] using fun n => z p ⟨n, m⟩, h.2 _ fun p m => by simp [m]]

theorem exists_small (c : S.Countable) (g : Perm Site) :
    ∃ (h : Perm Site) (T : Set Site), T.Countable ∧ (∀ s ∉ T, h s = s) ∧ (∀ s ∈ T, g s ≠ s) ∧ ∀ s ∈ S, h s = g s := by
  classical
  let T := {s | g s ≠ s ∧ ∃ t ∈ S, g.SameCycle t s}
  refine ⟨.ofSubtype (g.subtypePerm (p := (· ∈ T)) (by simp [T])), T, (c.biUnion fun t _ => Set.countable_range fun n : ℤ => (g ^ n) t).mono
    fun s ⟨_, t, m, e⟩ => Set.mem_biUnion m e, fun _ => Perm.ofSubtype_apply_of_not_mem _, fun _ h => h.1, fun s m => ?_⟩
  by_cases k : s ∈ T
  exacts [Perm.ofSubtype_apply_of_mem _ k, (Perm.ofSubtype_apply_of_not_mem _ k).trans (not_not.1 fun n => k ⟨n, s, m, .rfl⟩).symm]

variable [Constants N] [Constants N']

variable (R) in
def sign (p : Pt) : Big R := (1, negate p, -1)

end GaussianFoundations.Nullstellensatz.Gates

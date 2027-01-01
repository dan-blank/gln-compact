import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.HeightFunctions
import Functoriality.SmallRank.PadicGroups.LocalSections.OpenCell
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {l l' ν lam : Fin n → ℤ} {s s' : ℤ} {g u : Sp n (Fv F v)}
def sI (a : DoubledIndex₂ n) : ℤ := wtL (fun _ => 1) a
def pw (π : Equiv.Perm (DoubledIndex₂ n)) (lam : Fin n → ℤ) : Fin n → ℤ := fun x => wtL lam (π (.inl x))
variable {w : Sp n (Fv F v)} {π : Equiv.Perm (DoubledIndex₂ n)} {ε : DoubledIndex₂ n → Fv F v}
theorem doubledWeight_permWeight (h : IsSignedPermutationOf w π ε) (a) : wtL (pw π lam) a = wtL lam (π a) := by
  rcases a with a | a
  · rfl
  · rw [show Sum.inr a = (Sum.inl a : DoubledIndex₂ n).swap from rfl, h.swap, doubledWeight_swap, doubledWeight_swap]; rfl
theorem signedPerm_conj_torusElement (h : IsSignedPermutationOf w π ε) (lam) : w * tt v lam * w⁻¹ = tt v (pw π lam) :=
  Subtype.ext (Matrix.ext fun a b => by
    rw [h.conj, torusElement_val_eq_diagonal_unif_zpow, torusElement_val_eq_diagonal_unif_zpow]
    by_cases c : a = b
    · subst c; simp [h.sq, doubledWeight_permWeight h]
    · simp [c])
theorem signedPerm_conj_mem_unipotentRadical_iff (h : IsSignedPermutationOf w π ε) : w * g * w⁻¹ ∈ localUnipotentRadicalSp v (pw π lam) ↔ g ∈ localUnipotentRadicalSp v lam := by
  simp only [mem_uSp, doubledWeight_permWeight h, h.conj]
  refine (Equiv.forall₂_congr π π fun {a b} => imp_congr_right fun _ => ?_)
  by_cases c : a = b
  · subst c; simp [h.sq]
  · simp [c, h.ne]
variable {𝔣 : Fam n v}
end SymplecticTransfer.G4

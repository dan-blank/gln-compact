import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.HeightFunctions
import Functoriality.SmallRank.PadicGroups.LocalSections.OpenCell
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {l l' ν lam : Fin n → ℤ} {s s' : ℤ} {g u : Sp n (Fv F v)}
def sI (a : DoubledIndex₂ n) : ℤ := wtL (fun _ => 1) a
structure AD (l l' ν : Fin n → ℤ) (s s' : ℤ) : Prop where
  k1 : ∀ a b, wtL ν a < wtL ν b → wtL l a < wtL l b ∧ wtL l' a < wtL l' b
  k2 : ∀ a b, wtL ν a = wtL ν b → 2 * (wtL l a - wtL l b) = s * (sI a - sI b) ∧
    2 * (wtL l' a - wtL l' b) = s' * (sI a - sI b)
  ss : s * s' < 0
theorem AD.symm (A : AD l l' ν s s') : AD l' l ν s' s :=
  ⟨fun a b h => (A.k1 a b h).symm, fun a b h => (A.k2 a b h).symm, mul_comm s s' ▸ A.ss⟩
theorem AD.par (A : AD l l' ν s s') : parabolicSp v l ≤ parabolicSp v ν := fun _ h =>
  mem_parabolicSp.2 fun a b e => mem_parabolicSp.1 h a b (A.k1 a b e).1
theorem one_ne {a b : DoubledIndex₂ n} {f : DoubledIndex₂ n → ℤ} (h : f a ≠ f b) : (1 : Matrix _ _ (Fv F v)) a b = 0 :=
  one_apply_ne fun d => h (by rw [d])
theorem AD.opp (A : AD l l' ν s s') {a b} (c : wtL ν a = wtL ν b) :
    wtL l b ≤ wtL l a → wtL l' a ≤ wtL l' b := fun e => by
  obtain ⟨h1, h2⟩ := A.k2 a b c
  have := A.ss
  by_contra d
  have h3 : 0 < s' * (sI a - sI b) := by omega
  have h4 : 0 ≤ s * (sI a - sI b) := by omega
  have h5 : sI a - sI b ≠ 0 := fun e => by simp [e] at h3
  nlinarith [mul_nonneg h4 h3.le, mul_self_pos.2 h5]
theorem AD.S_of (A : AD l l' ν s s') (h : u ∈ leviSp v ν) (h' : u ∈ localUnipotentRadicalSp v l') : u ∈ localUnipotentRadicalSp v l' ⊓ localUnipotentRadicalSp v (-l) :=
  ⟨h', mem_uSp.2 fun a b e => by
    rw [doubledWeight_neg, doubledWeight_neg, neg_le_neg_iff] at e
    by_cases c : wtL ν a = wtL ν b
    · exact mem_uSp.1 h' a b (A.opp c e)
    · rw [mem_leviSp.1 h a b c, one_ne c]⟩
theorem AD.dec (A : AD l l' ν s s') (h : u ∈ localUnipotentRadicalSp v l') :
    ∃ x ∈ localUnipotentRadicalSp v ν, ∃ y ∈ localUnipotentRadicalSp v l' ⊓ localUnipotentRadicalSp v (-l), u = x * y :=
  have c := A.symm.par (uSp_le _ h)
  ⟨_, mul_leviProjection_inv_mem_radical c, _, A.S_of (leviProjection_mem_leviSp c) (pj_mem_uSp_of_mem_uSp c h), by group⟩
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

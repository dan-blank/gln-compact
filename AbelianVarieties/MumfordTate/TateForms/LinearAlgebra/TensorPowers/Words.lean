import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Defs02

open Matrix

namespace MumfordTateTateForms

namespace CyclicModuleMatrices

open scoped Classical

variable {n : ℕ} {J : Type} [Fintype J] {j : J → ℕ}

abbrev R0 (n : ℕ) {J : Type} (j : J → ℕ) : Type :=
  Σ p : (Σ i : J, Fin (j i + 1)), (Fin (p.2 : ℕ) → Fin n)

def L (x : R0 n j) : List (Fin n) := List.ofFn x.2

lemma L_length (x : R0 n j) : (L x).length = x.1.2 := by simp [L]

lemma R0_le (x : R0 n j) : (x.1.2 : ℕ) ≤ j x.1.1 := Nat.lt_succ_iff.mp x.1.2.isLt

def mk (i : J) (l : List (Fin n)) (h : l.length ≤ j i) : R0 n j :=
  ⟨⟨i, ⟨l.length, Nat.lt_succ_of_le h⟩⟩, l.get⟩

@[simp] lemma mk_fst (i : J) (l : List (Fin n)) (h : l.length ≤ j i) : (mk i l h).1.1 = i := rfl
@[simp] lemma mk_len (i : J) (l : List (Fin n)) (h : l.length ≤ j i) :
    ((mk i l h).1.2 : ℕ) = l.length := rfl
def tl (x : R0 n j) : R0 n j :=
  mk x.1.1 (L x).tail (by rw [List.length_tail, L_length]; have := R0_le x; omega)

@[simp] lemma tail_fst (x : R0 n j) : (tl x).1.1 = x.1.1 := rfl
variable {S : Type} [CommRing S]

def P (M : Matrix (Fin n) (Fin n) S) : List (Fin n) → List (Fin n) → S
  | [], [] => 1
  | a :: u, b :: w => M a b * P M u w
  | [], _ :: _ => 0
  | _ :: _, [] => 0

@[simp] lemma P_nil_nil (M : Matrix (Fin n) (Fin n) S) : P M [] [] = 1 := rfl
@[simp] lemma P_cons_cons (M : Matrix (Fin n) (Fin n) S) (a b : Fin n) (u w : List (Fin n)) :
    P M (a :: u) (b :: w) = M a b * P M u w := rfl
@[simp] lemma P_nil_cons (M : Matrix (Fin n) (Fin n) S) (b : Fin n) (w : List (Fin n)) :
    P M [] (b :: w) = 0 := rfl
@[simp] lemma P_cons_nil (M : Matrix (Fin n) (Fin n) S) (a : Fin n) (u : List (Fin n)) :
    P M (a :: u) [] = 0 := rfl

noncomputable def A (ι : Σ i : J, Fin (j i)) (a : Fin n) : Matrix (R0 n j ⊕ Fin 3) (R0 n j ⊕ Fin 3) ℤ :=
  Matrix.of fun r r' => match r, r' with
    | Sum.inl x, Sum.inl y =>
      if x.1.1 = ι.1 ∧ y.1.1 = ι.1 ∧ (y.1.2 : ℕ) = ι.2 ∧ L x = a :: L y then 1 else 0
    | _, _ => 0

@[simp] lemma A_lr (ι : Σ i : J, Fin (j i)) (a : Fin n) (x : R0 n j) (t : Fin 3) :
    A ι a (Sum.inl x) (Sum.inr t) = 0 := rfl
end CyclicModuleMatrices

end MumfordTateTateForms

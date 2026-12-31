import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Defs
import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Words

open Matrix

namespace MumfordTateTateForms

namespace ShearMatrices

open scoped Classical
open CyclicModuleMatrices

variable {n : ℕ} {J : Type} [Fintype J] {j : J → ℕ}
variable {S : Type} [CommRing S]

def ShearMatrixOrOne (Mv : (Σ i : J, Fin (j i)) → Matrix (Fin n) (Fin n) S) (i : J) (k : ℕ) :
    Matrix (Fin n) (Fin n) S :=
  if h : k < j i then Mv ⟨i, ⟨k, h⟩⟩ else 1

def PP (Mv : (Σ i : J, Fin (j i)) → Matrix (Fin n) (Fin n) S) (i : J) :
    List (Fin n) → List (Fin n) → S
  | [], [] => 1
  | a :: u, b :: w => ShearMatrixOrOne Mv i u.length a b * PP Mv i u w
  | [], _ :: _ => 0
  | _ :: _, [] => 0

variable (Mv : (Σ i : J, Fin (j i)) → Matrix (Fin n) (Fin n) S)

@[simp] lemma wordEntryProduct_nil_nil (i : J) : PP Mv i [] [] = 1 := rfl
@[simp] lemma wordEntryProduct_cons_cons (i : J) (a b : Fin n) (u w : List (Fin n)) :
    PP Mv i (a :: u) (b :: w) = ShearMatrixOrOne Mv i u.length a b * PP Mv i u w := rfl
@[simp] lemma wordEntryProduct_nil_cons (i : J) (b : Fin n) (w : List (Fin n)) : PP Mv i [] (b :: w) = 0 := rfl
@[simp] lemma wordEntryProduct_cons_nil (i : J) (a : Fin n) (u : List (Fin n)) : PP Mv i (a :: u) [] = 0 := rfl

end ShearMatrices

end MumfordTateTateForms

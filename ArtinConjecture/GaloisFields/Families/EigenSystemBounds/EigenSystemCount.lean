import ArtinConjecture.GaloisFields.Statements.FamilyComplexes.FiniteLevelAndLimit
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ComplexRankBound
open ArtinGalois.Fam

section lin
variable {L : Type} [Field L]

def Bd {r : ℕ → ℕ} (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) L) : ∀ i, Submodule L (Fin (r i) → L)
  | 0 => ⊥
  | i + 1 => LinearMap.range (d i).mulVecLin

def Sys {T : Type} {r : ℕ → ℕ} (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) L) (i : ℕ)
    (A : T → Matrix (Fin (r i)) (Fin (r i)) L) (f : T → L) : Prop :=
  ∃ x : Fin (r i) → L, x ∈ LinearMap.ker (d i).mulVecLin ∧ x ∉ Bd d i ∧
    ∀ t, ∃ k : ℕ, (A t - f t • (1 : Matrix _ _ L)) ^ k *ᵥ x ∈ Bd d i

theorem sys_congr {T : Type} {r r' : ℕ → ℕ} (e : r = r') {d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) L}
    {d' : ∀ i, Matrix (Fin (r' (i + 1))) (Fin (r' i)) L} {i : ℕ} {A : T → Matrix (Fin (r i)) (Fin (r i)) L}
    {A' : T → Matrix (Fin (r' i)) (Fin (r' i)) L} {f : T → L}
    (hd : ∀ j a b a' b', a.val = a'.val → b.val = b'.val → d j a b = d' j a' b')
    (hA : ∀ t a b a' b', a.val = a'.val → b.val = b'.val → A t a b = A' t a' b')
    (h : Sys d i A f) : Sys d' i A' f := by
  subst e
  have h1 : d = d' := funext fun j => Matrix.ext fun a b => hd j a b a b rfl rfl
  have h2 : A = A' := funext fun t => Matrix.ext fun a b => hA t a b a b rfl rfl
  rw [← h1, ← h2]; exact h

variable {T : Type} {r : ℕ → ℕ} (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) L) (i : ℕ)
  (A : T → Matrix (Fin (r i)) (Fin (r i)) L)

end lin
end ArtinGaloisProofs.ComplexRankBound

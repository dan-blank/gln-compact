import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.UnitaryWeilRepresentation
open Matrix MeasureTheory
open scoped Classical

variable {A : Type} [CommRing A] (c : A ≃+* A) {N : ℕ}

def dag {m n : Type} (x : Matrix m n A) : Matrix n m A := (x.map c)ᵀ

def J (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) A := fromBlocks 0 1 (-1) 0

def DoubledUnitaryGroup (N : ℕ) : Subgroup (GL (Fin N ⊕ Fin N) A) where
  carrier := {g | dag c g.1 * J N * g.1 = J N}
  one_mem' := by simp [dag]
  mul_mem' {a b} ha hb := by
    have ha' : dag c a.1 * J N * a.1 = J N := ha
    have hb' : dag c b.1 * J N * b.1 = J N := hb
    show dag c (a * b).1 * J N * (a * b).1 = J N
    rw [Units.val_mul]
    have e : dag c (a.1 * b.1) = dag c b.1 * dag c a.1 := by simp [dag, Matrix.map_mul, Matrix.transpose_mul]
    calc dag c (a.1 * b.1) * J N * (a.1 * b.1) = dag c b.1 * (dag c a.1 * J N * a.1) * b.1 := by
          rw [e]; simp only [Matrix.mul_assoc]
      _ = J N := by rw [ha', hb']
  inv_mem' {a} ha := by
    have h1 : dag c (a⁻¹).1 * dag c a.1 = 1 := by
      simp [dag, ← Matrix.transpose_mul, ← Matrix.map_mul]
    have h2 : a.1 * (a⁻¹).1 = 1 := by simp
    show dag c (a⁻¹).1 * J N * (a⁻¹).1 = J N
    have ha' : dag c a.1 * J N * a.1 = J N := ha
    calc dag c (a⁻¹).1 * J N * (a⁻¹).1 = dag c (a⁻¹).1 * (dag c a.1 * J N * a.1) * (a⁻¹).1 := by rw [ha']
      _ = (dag c (a⁻¹).1 * dag c a.1) * J N * (a.1 * (a⁻¹).1) := by simp only [Matrix.mul_assoc]
      _ = J N := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

structure Psi (A : Type) [CommRing A] (c : A ≃+* A) where
  ψ : AddChar A ℂ
  inv : ∀ a, ψ (c a) = ψ a
  nontriv : ∃ a, ψ a ≠ 1
  norm_one : ∀ a, ‖ψ a‖ = 1

end ArtinGalois.UnitaryWeilRepresentation

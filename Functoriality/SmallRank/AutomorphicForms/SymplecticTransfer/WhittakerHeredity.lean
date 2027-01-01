import Functoriality.SmallRank.PadicGroups.SymplecticModels.LeviGelfandKazhdan
import Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.BlockEmbeddings
import Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.Statement
import Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Functoriality.SmallRank.PadicGroups.Exponents.Symplectic
section
open NumberField Matrix Function
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer G1 G2 G4
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {lam lam' : Fin n → ℤ} {γ : ℤ → ℤ} {c : ℤ}
  {p : Sp n (Fv F v)}
structure Ref (lam lam' : Fin n → ℤ) (γ : ℤ → ℤ) : Prop where
  p' : ∀ a, 0 ≤ lam' a
  m : Monotone γ
  z : γ 0 = 0
  e : ∀ a, lam a = γ (lam' a)
namespace Ref
variable (R : Ref lam lam' γ)
include R
theorem nn (a) : 0 ≤ lam a := by rw [R.e, ← R.z]; exact R.m (R.p' a)
theorem pos (h : 0 < γ c) : 0 < c := lt_of_not_ge fun e => by have := R.m e; rw [R.z] at this; omega
end Ref
def md (lam lam' : Fin n → ℤ) (γ : ℤ → ℤ) (p : Sp n (Fv F v)) : ℝ :=
  ∏ c ∈ positiveWeightValues lam', blkAb v lam' c p ^ (rhoL lam' c - if 0 < γ c then rhoL lam (γ c) else 0)
def Fr (γ : ℤ → ℤ) (Y : Rp (leviSp v lam)) (ω : Rp (leviSp v lam')) (q : Y.Y →ₗ[ℂ] ω.Y) : Prop :=
  (∀ y, (∀ l, q (Y.π l y) = 0) → y = 0) ∧ ∀ (l : leviSp v lam) (h : l.1 ∈ parabolicSp v lam') y,
    q (Y.π l y) = (md lam lam' γ l.1 : ℂ) • ω.π ⟨pj lam' l.1, leviProjection_mem_leviSp h⟩ (q y)
end AutomorphicRepresentationsGL.Sp
end
end
section
open NumberField Matrix Function PiTensorProduct
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer G1 G2 G4 Lt Lc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {lam lam' : Fin n → ℤ} {γ : ℤ → ℤ} {c : ℤ}
namespace SymplecticLeviDatum
variable (D : SymplecticLeviDatum v n)
def Fr (D D' : SymplecticLeviDatum v n) (γ : ℤ → ℤ) (Ψ : D.Y →ₗ[ℂ] D'.Y) : Prop := (∃ y w, Ψ (tprod ℂ y ⊗ₜ w) ≠ 0) ∧
  ∀ p ∈ leviSp v D.lam, p ∈ parabolicSp v D'.lam → ∀ a h a' h', D.Comp p a h → D'.Comp p a' h' → ∀ t,
    Ψ (D.act a h t) = (md D.lam D'.lam γ p : ℂ) • D'.act a' h' (Ψ t)
end SymplecticLeviDatum
end AutomorphicRepresentationsGL.Sp
end
end
section
open NumberField Matrix Function PiTensorProduct
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer G1 G2 G4 Lt Lc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} {γ : ℤ → ℤ} {c : ℤ}
def ee (e : Fin m ↪o Fin n) : Fin m ⊕ Fin m ↪ Fin n ⊕ Fin n := e.toEmbedding.sumMap e.toEmbedding
theorem J_inc {A : Type} [CommRing A] (e : Fin m ↪o Fin n) :
    J (Fin n) A * inc A (ee e) = inc A (ee e) * J (Fin m) A := by
  ext x y
  rcases x with x | x <;> rcases y with y | y <;>
    simp [mul_apply, inc, ee, J, one_apply, Fintype.sum_sum_type, eq_comm] <;>
    rw [Finset.sum_eq_single y (fun b _ h => by simp [h.symm]) (by simp)] <;> split_ifs <;> simp_all
theorem blockExtension_mem_symplectic {A : Type} [CommRing A] (e : Fin m ↪o Fin n) (h : Sp m A) : Lt.ext (ee e) h.val ∈ Sp n A := by
  rw [SymplecticGroup.mem_iff, ext_T]
  have k : ∀ M : Matrix (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) A, (inc A (ee e))ᵀ * (inc A (ee e) * M) = M :=
    fun M => by rw [← Matrix.mul_assoc, inc_inc, Matrix.one_mul]
  have k1 : ∀ M : Matrix (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) A,
      J (Fin n) A * (inc A (ee e) * M) = inc A (ee e) * (J (Fin m) A * M) :=
    fun M => by rw [← Matrix.mul_assoc, J_inc, Matrix.mul_assoc]
  have k2 : (inc A (ee e))ᵀ * J (Fin n) A = J (Fin m) A * (inc A (ee e))ᵀ := by
    have := congrArg transpose (J_inc (A := A) e)
    simpa [J_transpose] using this
  have k3 : ∀ M : Matrix (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) A, h.val * (J (Fin m) A * (h.valᵀ * M)) = J (Fin m) A * M :=
    fun M => by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, SymplecticGroup.mem_iff.1 h.2]
  simp only [Lt.ext, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc, k, k1, k2, k3, Matrix.one_mul, Matrix.mul_one]
  abel
def symplecticBlockEmbedding (e : Fin m ↪o Fin n) (h : Sp m (Fv F v)) : Sp n (Fv F v) := ⟨_, blockExtension_mem_symplectic e h⟩
end AutomorphicRepresentationsGL.Sp
end
end

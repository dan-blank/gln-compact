import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Central.Basic

noncomputable section
namespace SteinbergForms.Hasse
open Module TensorProduct Finset Function

variable {F K A A' : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Ring A] [Algebra F A] [Ring A'] [Algebra F A']

structure Pres (σ : Gal(K/F)) (n : ℕ) (a : F) (A : Type) [Ring A] [Algebra F A] where
  ι : K →ₐ[F] A
  j : A
  j_mul (x) : j * ι x = ι (σ x) * j
  j_pow : j ^ n = algebraMap F A a

variable {σ : Gal(K/F)} {n : ℕ} {a b : F}

namespace Pres
variable (P : Pres σ n a A) (Q : Pres σ n a A')

@[simps] def map (f : A →ₐ[F] A') : Pres σ n a A' := ⟨f.comp P.ι, f P.j, fun x => by simp [← map_mul, P.j_mul], by simp [← map_pow, P.j_pow]⟩

def lin : (Fin n → K) →ₗ[F] A where
  toFun c := ∑ i, P.ι (c i) * P.j ^ i.1
  map_add' := by simp [add_mul, sum_add_distrib]
  map_smul' := by simp [smul_sum]

theorem lin_apply (c) : P.lin c = ∑ i, P.ι (c i) * P.j ^ i.1 := rfl

theorem ext {C : Type} [Ring C] (s : Surjective P.lin) {f g : A →+* C} (ι : ∀ x, f (P.ι x) = g (P.ι x)) (j : f P.j = g P.j) : f = g :=
  RingHom.ext (s.forall.2 fun c => by simp [lin_apply, ι, j])

variable (R : Type) [CommRing R] [Algebra F R] [Algebra R A] [IsScalarTower F R A]

def torus : R ⊗[F] K →ₐ[R] A := Algebra.TensorProduct.lift (Algebra.ofId R A) P.ι fun _ _ => Algebra.commutes ..

variable {R}

@[simp] theorem torus_tmul (r : R) (x) : P.torus R (r ⊗ₜ x) = r • P.ι x := (Algebra.smul_def ..).symm

theorem commute_torus (t x) : Commute (P.torus R t) (P.ι x) := by simpa using (Commute.all t (1 ⊗ₜ x)).map (P.torus R)

theorem j_torus (t) : P.j * P.torus R t = P.torus R (act R σ t) * P.j := by
  induction t using TensorProduct.inductionOn <;> simp [P.j_mul, mul_add, add_mul, *]

theorem twist_pow (h : Generates σ n) (t) : (P.torus R t * P.j) ^ n = algebraMap R A (Algebra.norm R t * algebraMap F R a) := by
  have := h.isGalois
  have e (k) : (P.torus R t * P.j) ^ k = P.torus R (∏ i ∈ range k, act R (σ ^ i) t) * P.j ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ih, mul_assoc, ← mul_assoc P.j, j_torus, prod_range_succ', mul_comm _ (act R _ t), map_mul, map_prod (act R σ)]
      simp only [act_act, pow_succ', mul_assoc, pow_zero, map_one, AlgHom.one_apply]
  rw [e, h.prod (act R · t), ← algebraMap_norm, P.j_pow, AlgHom.commutes, map_mul, ← IsScalarTower.algebraMap_apply]

@[simps] def twist (h : Generates σ n) (t : R ⊗[F] K) (e : Algebra.norm R t * algebraMap F R a = algebraMap F R b) : Pres σ n b A where
  ι := P.ι
  j := P.torus R t * P.j
  j_mul x := by rw [mul_assoc, P.j_mul, (P.commute_torus ..).left_comm]
  j_pow := by rw [P.twist_pow h, e, ← IsScalarTower.algebraMap_apply]

end Pres

end SteinbergForms.Hasse

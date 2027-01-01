import ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
import Reciprocity.RegularWeight.HeckeAlgebras.Satake.InverseParameter
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IntegralityThetaTwist
open ArtinGalois.Fam (inverseTransposeHom₄)
section alg
variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]

theorem th_val (g : GL (Fin n) R) : (inverseTransposeHom₄ g).val = (g⁻¹.val)ᵀ := rfl

def w0 (n : ℕ) (R : Type) [CommRing R] : GL (Fin n) R :=
  ⟨Matrix.of fun a b => if Fin.rev a = b then 1 else 0, Matrix.of fun a b => if Fin.rev a = b then 1 else 0,
    by ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single a.rev] <;> simp +contextual [Matrix.one_apply, eq_comm],
    by ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single a.rev] <;> simp +contextual [Matrix.one_apply, eq_comm]⟩

theorem w0_mul (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) : ((w0 n R).val * M) a b = M a.rev b := by
  simp [w0, Matrix.mul_apply]

theorem mul_w0 (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) : (M * (w0 n R).val) a b = M a b.rev := by
  have : ∀ x : Fin n, (x.rev = b) = (x = b.rev) := fun x =>
    propext ⟨fun h => by rw [← h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩
  simp [w0, Matrix.mul_apply, this]

theorem map_w0 (f : R →+* S) : GeneralLinearGroup.map f (w0 n R) = w0 n S := by
  apply Units.ext
  ext a b
  show f (if Fin.rev a = b then (1 : R) else 0) = _
  rw [apply_ite f, map_one, map_zero]
  rfl

theorem transposeInverse_diagonal (i : ℕ) (hi : i ≤ n) (t : Rˣ) :
    inverseTransposeHom₄ (RamanujanSelberg.blockScalarDiagonal i t : GL (Fin n) R) = w0 n R * (RamanujanSelberg.blockScalarDiagonal n t⁻¹ * RamanujanSelberg.blockScalarDiagonal (n - i) t) * w0 n R := by
  apply Units.ext
  ext a b
  rw [Units.val_mul, Units.val_mul, mul_w0, w0_mul, Units.val_mul]
  simp only [th_val, RamanujanSelberg.blockScalarDiagonal, Units.inv_mk, Matrix.diagonal_mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply]
  by_cases h : a = b
  · subst h
    rw [if_pos rfl, if_pos rfl]
    have h1 : a.rev.val < n := a.rev.isLt
    by_cases h2 : a.val < i
    · rw [if_pos h2, if_pos h1, if_neg (by rw [Fin.val_rev]; omega), mul_one]
    · rw [if_neg h2, if_pos h1, if_pos (by rw [Fin.val_rev]; omega), Units.inv_mul]
  · rw [if_neg (Ne.symm h), if_neg (fun e => h (Fin.rev_injective e))]

theorem dia_top_mul_comm (z : Rˣ) (g : GL (Fin n) R) : RamanujanSelberg.blockScalarDiagonal n z * g = g * RamanujanSelberg.blockScalarDiagonal n z := by
  apply Units.ext
  ext a b
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

end alg

section forms
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def ft (φ : RamanujanSelberg.G F n → ℂ) : RamanujanSelberg.G F n → ℂ := fun g => φ (inverseTransposeHom₄ g)

local instance instBorelSpaceForallBlkAd_artinConjecture (n i : ℕ) : BorelSpace (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F) := ⟨rfl⟩

variable {v : RamanujanSelberg.Pl F}

theorem out_eq {φ : RamanujanSelberg.G F n → ℂ} (hk : ∀ k ∈ RamanujanSelberg.KO v n, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v k) = φ g)
    (x : RamanujanSelberg.G F n) (a : GL (Fin n) (v.adicCompletion F)) :
    φ (x * RamanujanSelberg.finitePlaceEmbedding v (Quotient.out (a : GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n))) =
      φ (x * RamanujanSelberg.finitePlaceEmbedding v a) := by
  obtain ⟨k, hk'⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) a
  rw [hk', map_mul, ← mul_assoc, hk k.1 k.2]

end forms
end ArtinGaloisProofs.IntegralityThetaTwist

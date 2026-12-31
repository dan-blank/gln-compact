import Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.InertiaOnTilt
import Functoriality.SmallRank.GroupTheory.LarsenPink.SesquilinearForm

open scoped Matrix TensorProduct NNReal
open PadicHodge PadicHodge.T AutomorphyLiftingStatement Matrix Topology

namespace LarsenPink.TameInertiaTriangularForm
variable {p : ℕ} [Fact p.Prime]

theorem root_iff {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k) (μ : k) :
    M.charpoly.IsRoot μ ↔ (M - μ • 1).det = 0 := by
  rw [Polynomial.IsRoot, eval_charpoly, ← neg_sub, det_neg, smul_one_eq_diagonal]; simp

section
variable {n : ℕ} {R R' S A k : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing A] [CommRing k]
theorem M1 (f : R →+* S) {A B : Matrix (Fin n) (Fin n) R} {x : R} (h : A * B = x • 1) :
    (B.map f)ᵀ * (A.map f)ᵀ = f x • 1 := by
  rw [← transpose_mul, ← Matrix.map_mul, h]
  ext a b; simp [one_apply, eq_comm]; split_ifs <;> simp
theorem M2 (T T' : R →+* S) (fr : S →+* S) (φ : R →+* R) (w : R' →+* R) (h : ∀ x, fr (T x) = T' (φ x))
    {Y : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin n) R'} (e : Y.map φ = Y * B.map w) :
    (Y.map T)ᵀ.map fr = (B.map (T'.comp w))ᵀ * (Y.map T')ᵀ := by
  have := congrArg (fun M => (M.map T')ᵀ) e
  simp only [Matrix.map_mul, transpose_mul] at this
  exact (Matrix.ext fun a b => h _).trans this
theorem M3 (T : R →+* S) (g : S →+* S) (σ : R →+* R) (j : A →+* R) (r : A →+* k) (c : k →+* S)
    (h : ∀ x, g (T x) = T (σ x)) (h' : ∀ x, T (j x) = c (r x)) {Y : Matrix (Fin n) (Fin n) R}
    {ρ : GL (Fin n) A} (e : ρ.val.map j * Y.map σ = Y) :
    (Y.map T)ᵀ.map g = (Y.map T)ᵀ * (ρ⁻¹.val.map r)ᵀ.map c := by
  have := congrArg (fun M => ((ρ⁻¹.val.map j * M).map T)ᵀ) e
  simp only [← mul_assoc, ← Matrix.map_mul, Units.inv_mul] at this
  simp only [Matrix.map_one _ (map_zero _) (map_one _), one_mul, Matrix.map_mul, transpose_mul] at this
  refine (Matrix.ext fun a b => h _).trans (this.trans ?_)
  congr 1; ext a b; exact h' _
end

end LarsenPink.TameInertiaTriangularForm

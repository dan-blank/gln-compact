import Mathlib
import AnabelianGeometry.Foundations.Curves.ExactForms.ValueOfPower

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv Matrix

theorem selectionMatrix_mul_eq_submatrix {Ω : Type} [Field Ω] {m n ι : Type} [Fintype m] [DecidableEq m]
    (μ : Matrix m ι Ω) (T : n → m) :
    (Matrix.of fun r ρ => if ρ = T r then (1 : Ω) else 0) * μ = μ.submatrix T id := by
  ext r c
  simp [Matrix.mul_apply]

theorem adjugate_complement_mul_eq_zero {Ω : Type} [Field Ω] {g q : ℕ}
    (μ : Matrix (Fin g × Fin q) (Fin g × Fin (q - 1)) Ω)
    (σ : Fin g × Fin (q - 1) → Fin g × Fin q) (T : Fin g → Fin g × Fin q) :
    ((μ.submatrix σ id).det • (Matrix.of fun r ρ => if ρ = T r then (1 : Ω) else 0) -
      (μ.submatrix T id) * (μ.submatrix σ id).adjugate *
        (Matrix.of fun k ρ => if ρ = σ k then (1 : Ω) else 0)) * μ = 0 := by
  rw [Matrix.sub_mul, Matrix.smul_mul, selectionMatrix_mul_eq_submatrix, Matrix.mul_assoc, selectionMatrix_mul_eq_submatrix,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, sub_self]

theorem map_det_ne_zero_of_unit_mul_pow_eq_mulVec {k R : Type} [Field k] [CommRing R] {g M : ℕ} (hM : 1 ≤ M)
    (ψ : R →+* MvPolynomial (Fin g) k ⧸
      Ideal.span (Set.range fun j : Fin g => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ (M + 1)))
    (s : R) (hsu : IsUnit (ψ s)) (x : Fin g → R)
    (hx : ∀ i, ψ (x i) = Ideal.Quotient.mk _ (MvPolynomial.X i)) (a b : Matrix (Fin g) (Fin g) R)
    (hz : ∀ i, s * x i ^ M = ((b * a) *ᵥ x) i) : ψ a.det ≠ 0 := by
  classical
  let I := Ideal.span (Set.range fun j : Fin g => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ (M + 1))
  let J := Ideal.span (Set.range fun j : Fin g => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ M)
  let π := Ideal.Quotient.mk I
  set w : MvPolynomial (Fin g) k ⧸ I := ((hsu.unit⁻¹ : (MvPolynomial (Fin g) k ⧸ I)ˣ) : MvPolynomial (Fin g) k ⧸ I) with hw
  have hws : w * ψ s = 1 := hsu.val_inv_mul
  choose c0 hc0 using fun r j => Ideal.Quotient.mk_surjective (I := I) (w * ψ ((b * a) r j))
  let c : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) k) := Matrix.of c0
  have hcm : c.map π = w • (b * a).map ψ := by
    ext r j
    exact hc0 r j
  have hX : (⇑π ∘ fun j => (MvPolynomial.X j : MvPolynomial (Fin g) k)) = ⇑ψ ∘ x := by
    ext1 j
    exact (hx j).symm
  have hW := monomial_ideal_statement_holds k g M c (fun r => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π _ = 0
    rw [map_sub, map_pow, RingHom.map_mulVec, hcm, hX, Matrix.smul_mulVec, Pi.smul_apply,
      ← RingHom.map_mulVec, ← hz r, map_mul, map_pow, hx r, smul_eq_mul, ← mul_assoc, hws, one_mul]
    exact sub_self _)
  intro h0
  have hdc : π c.det = 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hcm, Matrix.det_smul, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, Matrix.det_mul, map_mul, h0, mul_zero, mul_zero]
  have hIJ : I ≤ J := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    show MvPolynomial.X j ^ (M + 1) ∈ J
    rw [pow_succ]
    exact J.mul_mem_right _ (Ideal.subset_span ⟨j, rfl⟩)
  have hcJ : c.det ∈ J := hIJ (Ideal.Quotient.eq_zero_iff_mem.mp hdc)
  apply prod_X_pow_notMem_span_X_pow (k := k) (g := g) hM
  have := J.sub_mem hcJ hW
  rwa [sub_sub_cancel] at this

end PadicSections.G

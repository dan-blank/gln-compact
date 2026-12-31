import ArtinConjecture.GaloisFields.Statements.Triangulation.HadamardMahler
import ForMathlib.Compatibility.Lemmas
open NumberField Matrix
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.HadamardNormBound

lemma norm_det_lt_one {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.PosSemidef)
    (ht : A.trace.re < 1) : ‖A.det‖ < 1 := by
  set ev := hA.isHermitian.eigenvalues with hev
  have h0 : ∀ i, 0 ≤ ev i := fun i => hA.eigenvalues_nonneg i
  have hs : ∑ i, ev i < 1 := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues] at ht
    simpa using ht
  have hl : ∀ i, ev i < 1 := fun i =>
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)) hs
  rw [hA.isHermitian.det_eq_prod_eigenvalues, norm_prod]
  have hn : ∀ i, ‖(ev i : ℂ)‖ = ev i := fun i => by simp [abs_of_nonneg (h0 i)]
  refine Eq.trans_lt (Finset.prod_congr rfl fun i _ => hn i) ?_
  let i : Fin N := ⟨0, hN⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (h0 i)
    (Finset.prod_le_one₀ (fun j _ => h0 j) (fun j _ => (hl j).le))) (hl i)

lemma place_step {N : ℕ} (hN : 0 < N) (H X : Matrix (Fin N) (Fin N) ℂ) (hH : H.PosDef)
    (hd : ∀ i, (star (fun a => X a i) ⬝ᵥ (H⁻¹ *ᵥ fun a => X a i)).re < 1 / N) :
    ‖X.det‖ ^ 2 < ‖H.det‖ := by
  have hA := hH.inv.posSemidef.conjTranspose_mul_mul_same X
  have ht : (Xᴴ * H⁻¹ * X).trace.re < 1 := by
    have e : ∀ i, (Xᴴ * H⁻¹ * X) i i = star (fun a => X a i) ⬝ᵥ (H⁻¹ *ᵥ fun a => X a i) := by
      intro i
      rw [Matrix.mul_assoc]
      rfl
    simp only [Matrix.trace, Matrix.diag, e, Complex.re_sum]
    calc _ < ∑ _i : Fin N, (1 / N : ℝ) := Finset.sum_lt_sum_of_nonempty
            ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i _ => hd i)
      _ = 1 := by simp [hN.ne']
  have h := norm_det_lt_one hN _ hA ht
  have hp : (0 : ℝ) < ‖H.det‖ := norm_pos_iff.2 hH.det_pos.ne'
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_nonsing_inv,
    norm_mul, norm_mul, norm_star, Ring.inverse_eq_inv', norm_inv] at h
  field_simp at h
  linarith

end ArtinGaloisProofs.HadamardNormBound

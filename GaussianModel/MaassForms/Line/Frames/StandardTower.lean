import GaussianModel.MaassForms.Line.Frames.Existence

noncomputable section
namespace Maass.Line
open GaussianFoundations Adic Filter Topology Polynomial Module Fractions
variable {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] (F : Quadratic ℓ E)
  {k : Lin} [Tensor k] [Complete k] (𝒜 : Adic σ E k) {r : σ → ℤ} {w W : ℝ} {ι : σ → Type} [∀ i, Fintype (ι i)] {d : σ → ℕ}

namespace Quadratic

theorem exists_inverse {r : ℤ} {H : E[X]} (s : H.Splits) (h : ∀ z, H.IsRoot z → (ℓ : ℝ) ^ (r + 1) ≤ ‖z‖) (M : ℕ) :
    ∃ G : E[X], G.natDegree ≤ M ∧ ℓ ^ M * F.gauss 0 r (1 - H * G) ≤ 1 := by
  have z : H.eval 0 ≠ 0 := fun e => (radius_pos _).not_ge ((h 0 e).trans_eq norm_zero)
  have e : F.gauss 0 (r + 1) H = ‖H.eval 0‖ := by
    rw [s.eq_prod_roots, map_mul, eval_mul, norm_mul, gauss_C, eval_C]; congr 1
    exact Multiset.prod_induction (fun g => F.gauss 0 (r + 1) g = ‖g.eval 0‖) _ (by simp +contextual) (by simp)
      (Multiset.forall_mem_map_iff.2 fun z m => by simpa using h z (isRoot_of_mem_roots m))
  obtain ⟨G, a, b, c⟩ : ∃ G : E[X], G.natDegree ≤ M ∧ X ^ M ∣ 1 - H * G ∧ F.gauss 0 (r + 1) (1 - H * G) ≤ 1 := by
    induction M with
    | zero => exact ⟨0, by simp⟩
    | succ M ih =>
      obtain ⟨G, a, ⟨g, b⟩, c⟩ := ih
      refine ⟨G + C (g.coeff 0 / H.eval 0) * X ^ M, (natDegree_add_le_of_degree_le a (natDegree_C_mul_X_pow_le ..)).trans M.le_succ, ?_, ?_⟩
      · obtain ⟨q, e⟩ : X ∣ g - C (g.coeff 0 / H.eval 0) * H := by simp [X_dvd_iff, coeff_zero_eq_eval_zero, z]
        exact ⟨q, by linear_combination b + X ^ M * e⟩
      · rw [mul_add, ← sub_sub, sub_eq_add_neg]
        refine (F.gauss_add_le ..).trans (max_le c (le_trans (le_of_eq ?_) ((F.le_gauss _ _ _ M).trans c)))
        have : F.gauss 0 (r + 1) X = (ℓ : ℝ) ^ (r + 1) := by simpa [(radius_pos _).le] using F.gauss_X_sub_C (b := 0) (j := r + 1) 0
        simp [b, e, this, coeff_X_pow_mul']; field_simp
  exact ⟨G, a, by simpa using (F.schwarz (a := 0) (s := M) 1 rfl (by simp) (by simpa)).trans c⟩

end Quadratic

theorem Fractions.exists_deep (h : Tendsto r σ.𝒰 atTop) : ∃ M, Density ℓ r M 0 ∧ ∀ B C : ℝ, ∀ᶠ i in σ.𝒰, Real.exp (B * σ.N i) / ℓ ^ M i ≤ Real.exp (C * σ.N i) := by
  have t : Tendsto (fun i => (ℓ : ℝ) ^ (r i).toNat) σ.𝒰 atTop := (tendsto_pow_atTop_atTop_of_one_lt one_lt_prime).comp
    (tendsto_atTop.2 fun n => (h.eventually_ge_atTop n).mono (by omega))
  refine ⟨fun i => ℓ ^ (r i).toNat * σ.N i, t.inv_tendsto_atTop.congr' ((h.eventually_ge_atTop 0).mono fun i p => ?_), fun B C => ?_⟩
  · obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le p
    have := prime_pos (ℓ := ℓ); have := σ.N_pos i
    simp [e, two_mul, zpow_add₀ (prime_pos (ℓ := ℓ)).ne']; field_simp
  · filter_upwards [(t.atTop_mul_const (Real.log_pos (one_lt_prime (ℓ := ℓ)))).eventually_ge_atTop (B - C)] with i l
    rw [prime_pow_eq_exp, ← Real.exp_sub, ← sub_mul]; push_cast; gcongr; linarith

theorem Fractions.tendsto_floor (p : 0 ≤ w) : Tendsto (fun i => (⌊w * σ.N i⌋₊ / σ.N i : ℝ)) σ.𝒰 (𝓝 w) := (tendsto_nat_floor_mul_div_atTop p).comp σ.tendsto_cast

end Maass.Line

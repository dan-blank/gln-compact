import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Trace

noncomputable section
namespace ProPGrothendieck.IR
open Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
section
open Polynomial
theorem exists_X_sub_one_pow_dvd_sub_comp {R : Type} [CommRing R] {N : ℕ} (u : IsUnit (N : R)) (q : R[X]) (n : ℕ) : ∃ g : R[X], (X - 1) ^ n ∣ q - g.comp (X ^ N) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨g, s, h⟩ := ih
    obtain ⟨v, hv⟩ := (u.pow n).exists_left_inv
    obtain ⟨w, hw⟩ : X - C 1 ∣ s - C (s.eval 1 * v) * (∑ i ∈ Finset.range N, X ^ i) ^ n := dvd_iff_isRoot.2 (by simp [eval_finsetSum, mul_assoc, hv])
    refine ⟨g + C (s.eval 1 * v) * (X - 1) ^ n, w, ?_⟩
    rw [add_comp, mul_comp, C_comp, pow_comp, sub_comp, X_comp, one_comp, ← mul_geom_sum, mul_pow]
    rw [C_1] at hw
    linear_combination h + (X - 1) ^ n * hw
theorem exists_aeval_pow_eq_self {R k E : Type} [CommRing R] [IsLocalRing R] [CommRing k] [Nontrivial k] [Ring E] [Algebra R E] (φ : R →+* k) {N n : ℕ} (u : IsUnit (N : R)) (a : E) (f : R[X]) (m : f.Monic)
    (z : aeval a f = 0) (h : f.map φ = (X - 1) ^ n) : ∃ g : R[X], aeval (a ^ N) g = a := by
  have := Submodule.le_of_le_smul_of_le_jacobson_bot (I := RingHom.ker φ) (N := (aeval (R := R) (a ^ N)).range.toSubmodule) (IsIntegral.fg_adjoin_singleton ⟨f, m, z⟩)
    ((IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ)).trans (IsLocalRing.maximalIdeal_le_jacobson _)) fun y hy => by
      obtain ⟨q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval R a).le hy
      obtain ⟨g, s, e⟩ := exists_X_sub_one_pow_dvd_sub_comp u q n
      have e1 : aeval a q = aeval (a ^ N) g + aeval a (((X - 1) ^ n - f) * s) := by
        rw [eq_add_of_sub_eq' e, map_add, aeval_comp, aeval_X_pow, sub_mul, map_sub, map_mul _ f, z, zero_mul, sub_zero]
      refine e1.symm ▸ Submodule.add_mem_sup ⟨g, rfl⟩ ?_
      rw [aeval_eq_sum_range]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ (pow_mem (Algebra.self_mem_adjoin_singleton R a) i)
      rw [RingHom.mem_ker, ← coeff_map]
      simp [h]
  exact this (Algebra.self_mem_adjoin_singleton R a)
variable {K : Type} [CommRing K] {h : ℕ} (ξ : Fin h ⊕ Fin h → K)
variable {ξ} {J J' : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K} {A A' : Module.End K (OrthogonalModSpan ξ)}
end
theorem exists_gram_det_ne_zero_of_mem_span {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Module.Finite K E] (B : E →ₗ[K] E →ₗ[K] K) (S : Set E) (s : S.Nonempty) {n : ℕ} (d : Module.finrank K E ≤ n) (a : Fin n → E)
    (ha : ∀ i, a i ∈ Submodule.span K S) (h : (of fun i j => B (a i) (a j)).det ≠ 0) : ∃ b : Fin n → E, (∀ i, b i ∈ S) ∧ (of fun i j => B (b i) (b j)).det ≠ 0 := by
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K S
  let b (i : Fin n) : E := if h : i.1 < _ then f ⟨i, h⟩ else s.some
  have this (i) : a i ∈ Submodule.span K (Set.range b) := Submodule.span_mono (by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j, j.2.trans_le ((Submodule.finrank_le _).trans d)⟩, dif_pos j.2⟩) (f2.ge (ha i))
  choose P hP using fun i => (Submodule.mem_span_range_iff_exists_fun K).1 (this i)
  refine ⟨b, fun i => by simp only [b]; split_ifs; exacts [f1 _, s.some_mem], fun z => h ?_⟩
  have e : (of fun i j => B (a i) (a j)) = of P * (of fun i j => B (b i) (b j)) * (of P)ᵀ := by
    ext i j
    simp only [← hP, mul_apply, of_apply, transpose_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  rw [e, det_mul, det_mul, z, mul_zero, zero_mul]
open MvPowerSeries
theorem mu_map_mulVec {R K : Type} [CommRing R] [CommRing K] (ev : R →+* K) {h : ℕ} (ξ : Fin h ⊕ Fin h → R) (J : Matrix _ _ R) (m : R) (H : ∀ w, mu ξ (J *ᵥ w) = m * mu ξ w) (w) :
    mu (ev ∘ ξ) (J.map ev *ᵥ w) = ev m * mu (ev ∘ ξ) w := by
  have a (v) : mu (ev ∘ ξ) (ev ∘ v) = ev (mu ξ v) := by simp [mu]
  refine LinearMap.congr_fun (f := kaPhi _ ∘ₗ mulVecLin _) (g := ev m • kaPhi _) (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_) w
  show mu (ev ∘ ξ) (J.map ev *ᵥ Pi.single i 1) = ev m * mu (ev ∘ ξ) (Pi.single i 1)
  have : (Pi.single i 1 : _ → K) = ev ∘ Pi.single i 1 := funext fun j => by simp [Pi.single_apply]
  rw [this, a, ← map_mul, ← H, ← a]
  exact congrArg _ (funext fun j => (RingHom.map_mulVec ev J _ j).symm)
end ProPGrothendieck.IR

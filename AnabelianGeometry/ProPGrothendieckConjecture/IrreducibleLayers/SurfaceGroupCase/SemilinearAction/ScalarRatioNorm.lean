import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Trace

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {K : Type} [Field K]
theorem middle_homology_trace_det {h : ℕ} (ξ : Fin h ⊕ Fin h → K) (n : ∃ i, IsUnit (ξ i)) : ∃ π : (Fin h ⊕ Fin h → K) →ₗ[K] (Fin (2 * h - 2) → K), (∀ v, ∃ w, mu ξ w = 0 ∧ π w = v) ∧ π ξ = 0 ∧
    (∀ (τ : K →+* K) (J : Matrix _ _ K), J *ᵥ (τ ∘ ξ) = ξ → ∃ M : Matrix _ _ K, ∀ w, mu ξ w = 0 → π (J *ᵥ (τ ∘ w)) = (τ ∘ π w) ᵥ* M) ∧
    ∀ (J : Matrix _ _ K) m (M : Matrix _ _ K), J *ᵥ ξ = ξ → (∀ w, mu ξ (J *ᵥ w) = m * mu ξ w) → (∀ w, mu ξ w = 0 → π (J *ᵥ w) = π w ᵥ* M) → M.trace = J.trace - 1 - m ∧ m * M.det = J.det := by
  obtain ⟨⟨b⟩, H⟩ := koszulMiddleHomologyFree_holds K h ξ n
  obtain ⟨π, e⟩ := (b.equivFun.toLinearMap ∘ₗ Submodule.mkQ _).exists_extend
  replace e : ∀ w : SymplecticOrthogonal ξ, π w = b.equivFun (Submodule.Quotient.mk w) := LinearMap.congr_fun e
  have s : ∀ v, ∃ w, mu ξ w = 0 ∧ π w = v := fun v => by
    obtain ⟨w, k⟩ := Submodule.Quotient.mk_surjective _ (b.equivFun.symm v)
    exact ⟨w, (mem_symplecticOrthogonal_iff ξ _).1 w.2, by rw [e, k, b.equivFun.apply_symm_apply]⟩
  have k : ∀ w, mu ξ w = 0 → (π w = 0 ↔ ∃ a : K, a • ξ = w) := fun w m => by
    rw [e ⟨w, (mem_symplecticOrthogonal_iff ξ _).2 m⟩, map_eq_zero_iff _ b.equivFun.injective, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton
  have z := (k ξ (mu_self_eq_zero ξ)).2 ⟨1, one_smul _ _⟩
  refine ⟨π, s, z, fun τ J f => ?_, fun J m M f g u => ?_⟩
  · choose y y1 y2 using fun j => s (Pi.single j 1)
    refine ⟨.of fun j => π (J *ᵥ (τ ∘ y j)), fun w m => ?_⟩
    obtain ⟨a, ha⟩ := (k (w - ∑ j, π w j • y j) (by simp only [← koszulMap_eq_mu, map_sub, map_sum, map_smul]; simp [koszulMap_eq_mu, m, y1])).1 (by
      simp only [map_sub, map_sum, map_smul, y2]; ext j; simp [Pi.single_apply])
    have : τ ∘ w = τ a • τ ∘ ξ + ∑ j, τ (π w j) • τ ∘ y j := by
      generalize π w = c at ha
      rw [← eq_sub_iff_add_eq.1 ha]; ext j; simp
    rw [this, mulVec_add, mulVec_smul, f, map_add, map_smul, z, smul_zero, zero_add, mulVec_sum, map_sum, vecMul_eq_sum]
    simp only [mulVec_smul, map_smul]
    rfl
  · obtain ⟨A, a, t, d⟩ := H J m f g
    have : LinearMap.toMatrix b b A = Mᵀ := by
      ext i j
      obtain ⟨w, k⟩ := Submodule.Quotient.mk_surjective _ (b j)
      obtain ⟨w', c, c'⟩ := a w
      have := u w ((mem_symplecticOrthogonal_iff ξ _).1 w.2)
      rw [← c, e, e, ← c', k] at this
      simpa [LinearMap.toMatrix_apply, vecMul, dotProduct, Finsupp.single_apply] using congrFun this i
    rw [← t, ← d, LinearMap.trace_eq_matrix_trace K b, ← LinearMap.det_toMatrix b, this, trace_transpose, det_transpose]
    exact ⟨rfl, rfl⟩
variable {r : ℕ}
theorem span_eq_top_of_trace_gram_det_ne_zero {N : Type} (ρ : N → Matrix (Fin r) (Fin r) K) (k : Fin (r ^ 2) → N) (h : (of fun i j => (ρ (k i) * ρ (k j)).trace).det ≠ 0) : Submodule.span K (Set.range ρ) = ⊤ := by
  have li : LinearIndependent K (ρ ∘ k) := Fintype.linearIndependent_iff.2 fun a e => congrFun (eq_zero_of_vecMul_eq_zero h (funext fun j => by
    simpa [vecMul, dotProduct, Finset.sum_mul, trace_sum] using congrArg (fun M => (M * ρ (k j)).trace) e))
  exact eq_top_iff.2 ((li.span_eq_top_of_card_eq_finrank' (by simp [finrank_matrix, sq])).ge.trans (Submodule.span_mono (Set.range_comp_subset_range _ _)))
def ttT (τ : K →+* K) (A : Matrix (Fin r) (Fin r) K) (v : Fin r → K) : Fin r → K := (τ ∘ v) ᵥ* A
variable {τ : K →+* K} {A A' : Matrix (Fin r) (Fin r) K} {n : ℕ} {a a' : K}
theorem semilinearMap_smul (s : K) (v : Fin r → K) : ttT τ A (s • v) = τ s • ttT τ A v := by
  rw [ttT, ttT, ← smul_vecMul]; congr 1; ext; simp
theorem semilinearMap_iterate_smul (n : ℕ) (s : K) (v : Fin r → K) : (ttT τ A)^[n] (s • v) = τ^[n] s • (ttT τ A)^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, semilinearMap_smul]
theorem comp_vecMul_eq_vecMul_map (v : Fin r → K) (M : Matrix (Fin r) (Fin r) K) : τ ∘ (v ᵥ* M) = (τ ∘ v) ᵥ* M.map τ := funext fun _ => RingHom.map_vecMul ..
end ProPGrothendieck.IR

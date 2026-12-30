import ZilberPink.Shimura.HermitianDomains.KillingForm
import ZilberPink.Shimura.HermitianDomains.FunctionalCalculus

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Finset
variable {n : ℕ} {L : LieLat n} {y H b u v w : Fin n → ℝ} {m μ : ℝ}

variable (L) in
def qf (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(killingFormMatrix L ℝ * tht L y)
variable (L) in
def MemCartanComplement (y H : Fin n → ℝ) : Prop := tht L y *ᵥ H = -H
theorem bracket_eigenvector_add (a : ad L ℝ H *ᵥ u = m • u) (c : ad L ℝ H *ᵥ v = μ • v) :
    ad L ℝ H *ᵥ ad L ℝ u *ᵥ v = (m + μ) • ad L ℝ u *ᵥ v := by rw [jac, a, c, ad_smul, smul_mulVec, mulVec_smul, add_smul]
theorem half {M : Type} [AddCommGroup M] [Module ℝ M] {x : M} (h : x = -x) : x = 0 := by
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero
variable (h : y ∈ pts L)
include h
theorem cartanForm_posDef : (qf L y).PosDef := h.2
theorem tt (v : Fin n → ℝ) : tht L y *ᵥ tht L y *ᵥ v = v := by rw [mulVec_mulVec, involution_mul_involution_eq_one h.1, one_mulVec]
theorem bracket_eq_zero_of_cartanInvolution_fixed (e : tht L y *ᵥ w = w) : ad L ℝ y *ᵥ w = 0 := half (by rw [← neg_mulVec, ← ad_mul_involution_eq_neg h.1, ← mulVec_mulVec, e])
theorem MemCartanComplement.anti (p : MemCartanComplement L y H) : tht L y * ad L ℝ H = -(ad L ℝ H * tht L y) := by rw [Hm_involution h.1, p, ad_neg, neg_mul]
theorem MemCartanComplement.sym (p : MemCartanComplement L y H) : (ad L ℝ H)ᵀ * qf L y = qf L y * ad L ℝ H := by
  rw [qf]
  linear_combination (norm := noncomm_ring) killingFormMatrix L ℝ * p.anti h - transpose_ad_mul_killingMatrix (L := L) H * tht L y
theorem MemCartanComplement.eig (p : MemCartanComplement L y H) (e : ad L ℝ H *ᵥ v = m • v) : ad L ℝ H *ᵥ tht L y *ᵥ v = -m • tht L y *ᵥ v := by
  rw [mulVec_mulVec, ← neg_eq_iff_eq_neg.2 (p.anti h), neg_mulVec, ← mulVec_mulVec, e, mulVec_smul, neg_smul]
theorem MemCartanComplement.le (p : MemCartanComplement L y H) (z : 0 ≤ μ) (k : y ∈ Submodule.span ℝ {w | ∃ a, -μ ≤ a ∧ ad L ℝ H *ᵥ w = a • w})
    (e : ad L ℝ H *ᵥ v = m • v) (o : v ≠ 0) : m ≤ μ := by
  obtain ⟨c⟩ := nonempty_symmetricFunctionalCalculus (cartanForm_posDef h) (p.sym h)
  have W : ∀ t x, x ∈ Submodule.span ℝ {w | ∃ a, t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} →
      ad L ℝ y *ᵥ x ∈ Submodule.span ℝ {w | ∃ a, -μ + t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} := fun t x q =>
    ((Submodule.map₂_span_span ℝ (mulVecBilin ℝ ℝ ∘ₗ adL L ℝ) _ _).le.trans (Submodule.span_mono (by
      rintro _ ⟨u, ⟨a, a1, a2⟩, w, ⟨a', b1, b2⟩, rfl⟩
      exact ⟨_, add_le_add a1 b1, bracket_eigenvector_add a2 b2⟩))) (Submodule.apply_mem_map₂ _ k q)
  by_contra g
  have q := (Submodule.span_le (p := LinearMap.ker (mulVecLin (c.E (-m))))).2
    (by rintro w ⟨a, a1, a2⟩; exact c.E_ne a2 (by linarith : -m < a).ne') (W _ _ (W m v (Submodule.subset_span ⟨m, le_rfl, e⟩)))
  have r := c.E_same (p.eig h e)
  nth_rw 1 [tht] at r
  rw [add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec, mulVec_add, mulVec_smul, show c.E (-m) *ᵥ _ = 0 from q,
    c.E_ne e (by linarith : -m < m).ne', smul_zero, add_zero] at r
  exact o (by rw [← tt h v, ← r, mulVec_zero])

omit h
variable (L) in
def cr (y e : Fin n → ℝ) : Fin n → ℝ := (-2 : ℝ) • ad L ℝ e *ᵥ tht L y *ᵥ e
variable (L) in
structure O0 (y : Fin n → ℝ) {ι : Type} [Fintype ι] (e : ι → Fin n → ℝ) : Prop where
  adCommuteTheta : ∀ i j, ad L ℝ (e i) *ᵥ e j = 0 ∧ (i ≠ j → ad L ℝ (e i) *ᵥ tht L y *ᵥ e j = 0)
  rest : ∀ i, ad L ℝ (y - ∑ j, (e j + tht L y *ᵥ e j)) *ᵥ e i = 0
  sl2 : ∀ i, ad L ℝ (ad L ℝ (e i) *ᵥ tht L y *ᵥ e i) *ᵥ e i = -(2 : ℝ)⁻¹ • e i
include h
theorem Pp_cr (e : Fin n → ℝ) : MemCartanComplement L y (cr L y e) := by
  rw [MemCartanComplement, cr, mulVec_smul, (Hm_involution h.1).br, tt h, ad_alt, smul_neg]

end ShimuraZilberPink.L

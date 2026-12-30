import ZilberPink.Shimura.HermitianDomains.StronglyOrthogonalComponents

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Finset
open NormedSpace (exp)
variable {n : ℕ} {L : LieLat n} {y y' z Y Y' b v : Fin n → ℝ} {m μ : ℝ} {ι : Type} [Fintype ι] {e : ι → Fin n → ℝ}

variable (L) in
def FrameBracketCombination (y : Fin n → ℝ) (e : ι → Fin n → ℝ) (τ : ι → ℝ) : Fin n → ℝ := ∑ i, τ i • cr L y (e i)
variable (L) in
def y0 (y : Fin n → ℝ) (e : ι → Fin n → ℝ) : Fin n → ℝ := y - ∑ j, (e j + tht L y *ᵥ e j)
theorem O0.c1 (o : O0 L y e) (i : ι) : ad L ℝ (cr L y (e i)) *ᵥ e i = e i := by
  rw [cr, ad_smul, smul_mulVec, o.sl2]; module
theorem O0.c2 (o : O0 L y e) {i j : ι} (d : i ≠ j) : ad L ℝ (cr L y (e i)) *ᵥ e j = 0 := by
  rw [cr, ad_smul, smul_mulVec, ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, (o.adCommuteTheta i j).1, ad_alt _ (e j),
    (o.adCommuteTheta j i).2 d.symm]
  simp
theorem O0.he (o : O0 L y e) (τ : ι → ℝ) (j : ι) : ad L ℝ (FrameBracketCombination L y e τ) *ᵥ e j = τ j • e j := by
  rw [FrameBracketCombination, ad_sum, sum_mulVec, sum_eq_single j (fun i _ d => by rw [ad_smul, smul_mulVec, o.c2 d, smul_zero]) (by simp), ad_smul,
    smul_mulVec, o.c1]
variable (h : y ∈ pts L)
include h
theorem memCartanComplement_frameCombination (τ : ι → ℝ) : MemCartanComplement L y (FrameBracketCombination L y e τ) := by
  rw [MemCartanComplement, FrameBracketCombination, mulVec_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [mulVec_smul, Pp_cr h, smul_neg]
theorem th_y0 : tht L y *ᵥ y0 L y e = y0 L y e := by
  simp only [y0, mulVec_sub, involution_mulVec_self, mulVec_sum, mulVec_add, tt h, add_comm]
namespace O0
variable (o : O0 L y e) (τ : ι → ℝ)
include o
theorem hf (j : ι) : ad L ℝ (FrameBracketCombination L y e τ) *ᵥ tht L y *ᵥ e j = -τ j • tht L y *ᵥ e j := (memCartanComplement_frameCombination h τ).eig h (o.he τ j)
theorem r2 (i : ι) : ad L ℝ (y0 L y e) *ᵥ tht L y *ᵥ e i = 0 := by
  rw [← th_y0 h, ← (Hm_involution h.1).br, show ad L ℝ (y0 L y e) *ᵥ e i = 0 from o.rest i, mulVec_zero]
theorem h0 : ad L ℝ (FrameBracketCombination L y e τ) *ᵥ y0 L y e = (0 : ℝ) • y0 L y e := by
  rw [ad_alt, FrameBracketCombination, mulVec_sum, sum_eq_zero, neg_zero, zero_smul]
  intro i _
  rw [cr, mulVec_smul, mulVec_smul, jac, o.r2 h, show ad L ℝ (y0 L y e) *ᵥ e i = 0 from o.rest i, ad_0]
  simp
theorem app (c : SymmetricFunctionalCalculus (qf L y) (ad L ℝ (FrameBracketCombination L y e τ))) (f : ℝ → ℝ) :
    c.F f *ᵥ y = f 0 • y0 L y e + ∑ i, (f (τ i) • e i + f (-τ i) • tht L y *ᵥ e i) := by
  rw [← c.app (o.h0 h τ), y0, mulVec_sub, mulVec_sum]
  simp only [mulVec_add, c.app (o.he τ _), c.app (o.hf h τ _), sub_add_cancel]
theorem le (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (FrameBracketCombination L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : m ≤ μ :=
  (memCartanComplement_frameCombination h τ).le h z (Set.mem_of_eq_of_mem (sub_add_cancel y _).symm (add_mem
    (Submodule.subset_span ⟨0, neg_nonpos.2 z, o.h0 h τ⟩) (sum_mem fun i _ => add_mem
      (Submodule.subset_span ⟨_, (abs_le.1 (t i)).1, o.he τ i⟩)
      (Submodule.subset_span ⟨_, neg_le_neg (abs_le.1 (t i)).2, o.hf h τ i⟩)))) k d
theorem ge (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (FrameBracketCombination L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : -m ≤ μ :=
  o.le h τ z t ((memCartanComplement_frameCombination h τ).eig h k) fun q => d (by rw [← tt h v, q, mulVec_zero])
end O0
omit h in
theorem ex_eq {Q : Matrix (Fin n) (Fin n) ℝ} (c : SymmetricFunctionalCalculus Q (ad L ℝ Y)) :
    exp (ad L ℝ Y) = c.F Real.exp ∧ exp (-ad L ℝ Y) = c.F (Real.exp ∘ Neg.neg) :=
  ⟨(congrArg exp c.id.symm).trans (c.exp id), (congrArg exp (by rw [map_neg, c.id])).trans (c.exp (-id))⟩
omit h in
theorem ex_inv (A : Matrix (Fin n) (Fin n) ℝ) : exp A * exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem O0.key (o : O0 L y e) (τ l : ι → ℝ) (t : ∀ i, (1 - τ i) * Real.exp (l i) = 1 + τ i) :
    (1 - ad L ℝ (FrameBracketCombination L y e τ)) *ᵥ exp (ad L ℝ (FrameBracketCombination L y e l)) *ᵥ y = (1 + ad L ℝ (FrameBracketCombination L y e τ)) *ᵥ y := by
  obtain ⟨c⟩ := nonempty_symmetricFunctionalCalculus (cartanForm_posDef h) ((memCartanComplement_frameCombination (e := e) h l).sym h)
  have := o.app h l c 1
  rw [map_one, one_mulVec] at this
  rw [(ex_eq c).1, o.app h, congrArg (1 + ad L ℝ (FrameBracketCombination L y e τ)).mulVec this]
  simp only [sub_mulVec, add_mulVec, one_mulVec, mulVec_add, mulVec_sum, mulVec_smul, o.he, o.hf h, o.h0 h, Real.exp_zero,
    Pi.one_apply, one_smul, zero_smul, add_zero, sub_zero]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  have k : (1 + τ i) * Real.exp (-l i) = 1 - τ i := by rw [← t, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linear_combination (norm := module) t i • e i + k • tht L y *ᵥ e i
theorem MemCartanComplement.ex (p : MemCartanComplement L y Y) : PreservesBracket₂ L (exp (ad L ℝ Y)) ∧ exp (ad L ℝ Y) * tht L y = tht L y * exp (-ad L ℝ Y) ∧
    (qf L y * exp (-ad L ℝ Y)).PosDef ∧ ∀ b, ad L ℝ Y *ᵥ b = 0 → exp (ad L ℝ Y) *ᵥ b = b := by
  obtain ⟨c⟩ := nonempty_symmetricFunctionalCalculus (cartanForm_posDef h) (p.sym h)
  rw [(ex_eq c).1, (ex_eq c).2]
  refine ⟨c.ind (f := (AddMonoidHom.mulLeft (c.F Real.exp)).comp (adL L ℝ).toAddMonoidHom)
    (g := (AddMonoidHom.mulRight (c.F Real.exp)).comp (adL L ℝ ∘ₗ mulVecLin (c.F Real.exp)).toAddMonoidHom) fun a _ u k => ?_,
    c.tw c (fun _ _ _ k => p.eig h k) _, c.pos _ fun _ _ => Real.exp_pos _, fun b k => by
      rw [c.app (k.trans (zero_smul ℝ b).symm), Real.exp_zero, one_smul]⟩
  change _ * ad L ℝ u = ad L ℝ (_ *ᵥ u) * _
  rw [c.tw c (φ := (a + ·)) fun _ _ _ k' => bracket_eigenvector_add k k', c.app k, ad_smul, smul_mul_assoc, ← mul_smul_comm, ← map_smul]
  exact congrArg _ (c.ext _ _ fun x _ => Real.exp_add a x)
theorem MemCartanComplement.sq (p : MemCartanComplement L y Y) (t : tht L z = tht L y) : tht L y * tht L (exp (ad L ℝ Y) *ᵥ z) = exp (-ad L ℝ Y) * exp (-ad L ℝ Y) := by
  rw [(p.ex h).1.tht (ex_inv _), t, (p.ex h).2.1, ← mul_assoc, ← mul_assoc, involution_mul_involution_eq_one h.1, one_mul]
end ShimuraZilberPink.L

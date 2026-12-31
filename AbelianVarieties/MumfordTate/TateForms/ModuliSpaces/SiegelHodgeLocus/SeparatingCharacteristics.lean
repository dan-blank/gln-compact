import AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.ThetaJetDecay
import AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.SectionSums
import AbelianVarieties.MumfordTate.TateForms.Heights.AuxiliaryFunction.ZerosCongruence

open Complex Matrix

namespace MumfordTateTateForms.AH

variable {g d e : ℕ} {J : Type} [Fintype J] [DecidableEq J] {w : Ten ℤ J (g + g)}
  {k : Mat ℝ (g + g)} {Ω u A : Mat ℂ g} {β : Mat ℤ (g + g)}

theorem ratToReal_intToRat_eq_map_intCast (β : Mat ℤ (g + g)) : qr (zq β) = β.map (Int.castRingHom ℝ) := by
  ext; simp [qr, zq]
theorem isSymplectic_intCast (hβ : IsSymplecticMatrix β) : IsSymplecticMatrix (qr (zq β)) := ratToReal_intToRat_eq_map_intCast β ▸ hβ.map _
theorem Act.period_mul_eq_of_action (h : Act β Ω u A) : NormalizedPeriodMatrix Ω * cx (qr (zq β)) = A * NormalizedPeriodMatrix u := by
  rw [ratToReal_intToRat_eq_map_intCast]; exact h.2.2.2
theorem symplectic_inv_mul_self (hk : IsSymplecticMatrix k) : k⁻¹ * k = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hk.isUnit)
theorem symplectic_mul_inv₂ (hk : IsSymplecticMatrix k) : k * k⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hk.isUnit)

theorem period_eq_of_periodMatrix_mul_eq {T} (hA : IsUnit A) (e : NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * T = A * NormalizedPeriodMatrix u) : per T = u := by
  rw [per, e, submatrix_mul_periodMatrix_castAdd, submatrix_mul_periodMatrix_natAdd, ← Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hA), Matrix.one_mul]

theorem Act.period_mul_eq_of_act (hk : IsSymplecticMatrix k) (h : Act β (per (cx k)) u A) : per (cx (k * qr (zq β))) = u := by
  obtain ⟨B, hB, e⟩ := symplectic_frame_period_factorisation hk
  refine period_eq_of_periodMatrix_mul_eq (hB.mul h.2.2.1) ?_
  rw [complexifyMatrix_mul₂, ← Matrix.mul_assoc, e, Matrix.mul_assoc, h.period_mul_eq_of_action, Matrix.mul_assoc]

theorem Act.period_mul_inv_eq_of_act (hβ : IsSymplecticMatrix β) (hk : IsSymplecticMatrix k) (h : Act β Ω (per (cx k)) A) :
    per (cx (k * (qr (zq β))⁻¹)) = Ω := by
  obtain ⟨B, hB, e⟩ := symplectic_frame_period_factorisation hk
  refine period_eq_of_periodMatrix_mul_eq (hB.mul (isUnit_nonsing_inv_iff.2 h.2.2.1)) ?_
  rw [complexifyMatrix_mul₂, ← Matrix.mul_assoc, e, ← Matrix.mul_one (NormalizedPeriodMatrix Ω), ← complexify_one_eq, ← symplectic_mul_inv₂ (isSymplectic_intCast hβ),
    complexifyMatrix_mul₂, ← Matrix.mul_assoc (NormalizedPeriodMatrix Ω), h.period_mul_eq_of_action, Matrix.mul_assoc B A⁻¹, Matrix.mul_assoc A,
    nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 h.2.2.1), Matrix.mul_assoc]

theorem exists_act (hβ : IsSymplecticMatrix β) (h : Sieg u) : ∃ Ω A, Act β Ω u A := by
  obtain ⟨k, hk, rfl⟩ := h.exists_frame
  have s := hk.mul (isSymplectic_intCast hβ).inv
  obtain ⟨A, hA, e⟩ := symplectic_frame_period_factorisation s
  obtain ⟨A', hA', e'⟩ := symplectic_frame_period_factorisation hk
  refine ⟨_, A⁻¹ * A', (isUnit_submatrix_and_siegel_period_of_isSp s).2, h, (isUnit_nonsing_inv_iff.2 hA).mul hA', ?_⟩
  have c := congrArg (fun X : Matrix (Fin g) _ ℂ => X * cx (qr (zq β))) e
  simp only [Matrix.mul_assoc, ← complexifyMatrix_mul₂, symplectic_inv_mul_self (isSymplectic_intCast hβ), Matrix.mul_one] at c
  rw [Matrix.mul_assoc, ← e', c, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hA)]
  congr 1

theorem lower_property {H : ℝ} (h : Bd H u) (x : Fin (g + g) → ℝ) :
    ‖x‖ ≤ (1 + H * g + H * (H * g)) * ‖NormalizedPeriodMatrix u *ᵥ rc x‖ := by
  have H0 : 0 ≤ H := (matrixNorm_nonneg₅ _).trans h.2
  set z := NormalizedPeriodMatrix u *ᵥ rc x with hz
  have z0 := norm_nonneg z
  have e : ∀ i, z i = (u *ᵥ rc (fs x)) i + sn x i := fun i => by
    simp [hz, mulVec, dotProduct, Fin.sum_univ_add, rc, fs, sn, one_apply, -Fin.natAdd_eq_addNat]
  have y : ∀ i, |(u.map im *ᵥ fs x) i| ≤ ‖z‖ := fun i => by
    refine le_trans (le_of_eq ?_) ((abs_im_le_norm _).trans (norm_le_pi_norm z i))
    simp [e, mulVec, dotProduct, rc]
  have a : ‖fs x‖ ≤ H * g * ‖z‖ := by
    have q : fs x ⬝ᵥ u.map im *ᵥ fs x ≤ g * (‖fs x‖ * ‖z‖) := by
      refine (Finset.sum_le_card_nsmul _ _ (‖fs x‖ * ‖z‖) fun i _ => (le_abs_self _).trans ?_).trans
        (by simp)
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm (fs x) i) (y i) (abs_nonneg _) (norm_nonneg _)
    have n : ‖fs x‖ ≤ √(H * g * ‖z‖ * ‖fs x‖) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.abs_le_sqrt ?_
      have : fs x i * fs x i ≤ fs x ⬝ᵥ fs x := Finset.single_le_sum
        (f := fun i => fs x i * fs x i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
      nlinarith [h.1 (fs x), mul_le_mul_of_nonneg_left q H0]
    have := (Real.le_sqrt (norm_nonneg _) (by positivity)).1 n
    rcases (norm_nonneg (fs x)).eq_or_lt with o | o
    · rw [← o]; positivity
    · nlinarith
  have r : ‖rc (fs x)‖ ≤ ‖fs x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    simpa [rc] using norm_le_pi_norm (fs x) i
  have p : 0 ≤ H * g * ‖z‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have : ‖x (Fin.castAdd g i)‖ ≤ _ := norm_le_pi_norm (fs x) i
    nlinarith [mul_nonneg H0 p]
  · have : ‖x (Fin.natAdd g i)‖ = ‖z i - (u *ᵥ rc (fs x)) i‖ := by simp [e, sn]
    have t := ((norm_le_pi_norm _ i).trans (norm_mulVec_le u (rc (fs x)))).trans
      (mul_le_mul h.2 (r.trans a) (norm_nonneg _) H0)
    nlinarith [norm_sub_le (z i) ((u *ᵥ rc (fs x)) i), norm_le_pi_norm z i]

theorem exists_symplectic_size_le (g : ℕ) (H : ℝ) : ∃ C, ∀ k : Mat ℝ (g + g), IsSymplecticMatrix k → Bd H (per (cx k)) → nm k ≤ C := by
  set C := nm (StandardAlternatingMatrix₂ ℝ g) * ((1 + H * g + H * (H * g)) * (H + 1))
  refine ⟨∑ _i : Fin (g + g), ∑ _j : Fin (g + g), √C, fun k hk h => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => Real.abs_le_sqrt ?_⟩
  have H0 : 0 ≤ H := (matrixNorm_nonneg₅ _).trans h.2
  have a : ‖NormalizedPeriodMatrix (per (cx k)) *ᵥ rc fun i => FrameComplexStructure₅ k i j‖ ≤ H + 1 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have : (NormalizedPeriodMatrix (per (cx k)) *ᵥ rc fun i => FrameComplexStructure₅ k i j) a = _ := congrFun (congrFun (periodMatrix_mul_complexStructure hk) a) j
    rw [this, Matrix.smul_apply, norm_smul, norm_I, one_mul]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [periodMatrix_castAdd]; linarith [norm_entry_le_matrixNorm₂ (per (cx k)) a j, h.2]
    · rw [periodMatrix_natAdd, one_apply]; split_ifs <;> simp [H0]; linarith
  have b : (StandardAlternatingMatrix₂ ℝ g *ᵥ fun i => FrameComplexStructure₅ k i j) j = -∑ i, k i j ^ 2 := by
    change (StandardAlternatingMatrix₂ ℝ g * FrameComplexStructure₅ k) j j = _
    rw [complexStructure_eq_mul_transpose_mul hk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, symplecticForm_mul_self, neg_one_mul]
    simp [mul_apply, sq]
  have c := ((norm_le_pi_norm _ j).trans (norm_mulVec_le (StandardAlternatingMatrix₂ ℝ g) _)).trans (mul_le_mul_of_nonneg_left
    ((lower_property h _).trans (mul_le_mul_of_nonneg_left a (by positivity))) (matrixNorm_nonneg₅ _))
  rw [b, norm_neg] at c
  exact (Finset.single_le_sum (f := fun i => k i j ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)).trans ((le_abs_self _).trans c)

theorem act_bd (hβ : IsSymplecticMatrix β) (H : ℝ) : ∃ H' : ℝ, ∀ Ω u A, Act β Ω u A → Bd H u → Bd H' Ω := by
  obtain ⟨C, hC⟩ := exists_symplectic_size_le g H
  obtain ⟨D, D1, hD⟩ := per_bound g
  set t := C * nm (qr (zq β))⁻¹
  refine ⟨D * t ^ 4 + D * t ^ 2, fun Ω u A a b => ?_⟩
  obtain ⟨k, hk, rfl⟩ := a.2.1.exists_frame
  obtain ⟨n, r⟩ := hD _ (hk.mul (isSymplectic_intCast hβ).inv)
  rw [a.period_mul_inv_eq_of_act hβ hk] at n r
  have l : nm (k * (qr (zq β))⁻¹) ≤ t :=
    (matrixNorm_mul_le₄ _ _).trans (mul_le_mul_of_nonneg_right (hC k hk b) (matrixNorm_nonneg₅ _))
  have := matrixNorm_nonneg₅ (k * (qr (zq β))⁻¹)
  refine ⟨fun v => (r v).trans (mul_le_mul_of_nonneg_right ?_ ?_), n.trans ?_⟩
  · exact le_add_of_nonneg_of_le (by positivity) (by gcongr)
  · simpa using a.1.2.posSemidef.dotProduct_mulVec_nonneg v
  · exact le_add_of_le_of_nonneg (by gcongr) (by positivity)

theorem translate_comp_symplectic_mulVec (hk : IsSymplecticMatrix k) (y F) : tr y (fun x => F (k *ᵥ x)) = fun x => tr (k *ᵥ y) F (k *ᵥ x) := by
  funext x; simp [tr, realSymplecticForm_mulVec hk, mulVec_add]
theorem translate_translate_comm (a b : Fin (g + g) → ℝ) (F) : tr a (tr b F) = ee (RealAlternatingForm b a) • tr b (tr a F) := by
  rw [tr_tr, tr_tr, smul_smul, ← expTwoPiI_add₂, add_comm b, symplecticForm_antisymm₃ a b]
  congr 2; ring
theorem intCast_mulVec_divVector (M : ℕ) (m) : qr (zq β) *ᵥ rr M m = rr M (β *ᵥ m) := by
  ext; simp [qr, zq, rr, mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
theorem intCast_mulVec_intVector (m) : qr (zq β) *ᵥ zr m = zr (β *ᵥ m) := by
  ext; simp [qr, zq, zr, mulVec, dotProduct]
theorem mo_norm (x : ℝ) : ‖ee x‖ = 1 := by simp [ee, norm_exp]
theorem theta_symplectic_eq_smul_half_translate (hF : Facts g) (hβ : IsSymplecticMatrix β) : ∃ h, ∀ Ω u A, Act β Ω u A → ∃ c : ℂ, c ≠ 0 ∧
    (fun x => thetaConstantWithChar Ω (qr (zq β) *ᵥ x)) = c • tr (rr 2 h) (thetaConstantWithChar u) := by
  have s := isSymplectic_intCast hβ
  have G : ∀ Ω u A, Act β Ω u A → ∀ F, (fun x => thetaConstantWithChar Ω (qr (zq β) *ᵥ x)) = F → F ≠ 0 ∧ IsSec u F ∧
      ∀ l, tr (zr l) F = (-1 : ℂ) ^ (fs (β *ᵥ l) ⬝ᵥ sn (β *ᵥ l)) • F := by
    rintro Ω u A a _ rfl
    refine ⟨fun z => ?_, ?_, fun l => by rw [translate_comp_symplectic_mulVec s, intCast_mulVec_intVector, hF.per _ a.1]; rfl⟩
    · obtain ⟨x, hx⟩ := hF.big _ a.1
      have := congrFun z ((qr (zq β))⁻¹ *ᵥ x)
      simp only [mulVec_mulVec, symplectic_mul_inv₂ s, one_mulVec] at this
      norm_num [this] at hx
    · obtain ⟨k, hk, rfl⟩ := a.1.exists_frame
      exact a.period_mul_eq_of_act hk ▸ hF.act k _ _ hk s (hF.sec _ a.1)
  obtain ⟨Ω₀, A₀, a₀⟩ := exists_act hβ (isUnit_submatrix_and_siegel_period_of_isSp isSymplectic_one).2
  obtain ⟨n₀, s₀, p₀⟩ := G _ _ _ a₀ _ rfl
  obtain ⟨c₀, h, e₀⟩ := hF.sign _ _ a₀.2.1 ⟨s₀, fun l => ⟨_, by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp, p₀ l⟩⟩
  have χ : ∀ l, (-1 : ℂ) ^ (fs (β *ᵥ l) ⬝ᵥ sn (β *ᵥ l))
      = ee (RealAlternatingForm (rr 2 h) (zr l)) * (-1) ^ (fs l ⬝ᵥ sn l) := fun l => by
    apply smul_left_injective ℂ n₀
    simp only
    rw [← p₀, e₀, translate_smul₂, translate_translate_comm, hF.per _ a₀.2.1, translate_smul₂]
    simp only [smul_smul]
    rw [mul_comm]
  refine ⟨h, fun Ω u A a => ?_⟩
  obtain ⟨n, s₁, p⟩ := G _ _ _ a _ rfl
  obtain ⟨c, e⟩ := hF.uniq u _ a.2.1 (hF.trans u _ (-rr 2 h) a.2.1 s₁) fun l => by
    rw [translate_translate_comm, p, translate_smul₂, smul_smul, χ, ← mul_assoc, ← expTwoPiI_add₂, ← symplecticForm_add_left₂]
    simp [RealAlternatingForm, expTwoPiI_zero]
  have e' := congrArg (tr (rr 2 h)) e
  rw [tr_tr, symplecticForm_antisymm₃, symplecticForm_neg_right, symplecticForm_self₄, add_neg_cancel, translate_zero₂,
    translate_smul₂] at e'
  simp only [neg_zero, zero_div, expTwoPiI_zero, one_smul] at e'
  exact ⟨c, fun z => n (by rw [e', z, zero_smul]), e'⟩

end MumfordTateTateForms.AH

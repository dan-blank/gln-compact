import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.MinorsModIdeal

open Matrix Filter Topology Fintype NumberField
noncomputable section
namespace MumfordTateTateForms.N
open MumfordTateTateForms.Q MumfordTateTateForms.T

theorem rankDrop_det_le {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (x y : n → ℝ)
    (h : ∀ i j, ‖M i j‖ ≤ Real.exp (x i + y j)) :
    ‖M.det‖ ≤ ((card n).factorial : ℝ) * Real.exp (∑ i, x i + ∑ j, y j) := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have key : ∀ σ : Equiv.Perm n, ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤
      Real.exp (∑ i, x i + ∑ j, y j) := by
    intro σ
    have h1 : ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ = ∏ i, ‖M (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs, norm_prod]
    rw [h1]
    calc ∏ i, ‖M (σ i) i‖ ≤ ∏ i, Real.exp (x (σ i) + y i) :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => h _ _)
      _ = Real.exp (∑ i, x i + ∑ j, y j) := by
          rw [← Real.exp_sum, Finset.sum_add_distrib, Equiv.sum_comp σ x]
  calc ∑ σ : Equiv.Perm n, ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖
      ≤ ∑ _σ : Equiv.Perm n, Real.exp (∑ i, x i + ∑ j, y j) :=
        Finset.sum_le_sum (fun σ _ => key σ)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem rankModIdeal_submatrix_le {R κ ι μ ν : Type} [CommRing R] [Fintype ι] [Fintype ν] (I : Ideal R)
    (hI : I.IsMaximal) (A : Matrix κ ι R) (a : μ → κ) (b : ν → ι) :
    rkI I (A.submatrix a b) ≤ rkI I A := by
  haveI := hI
  letI := Ideal.Quotient.field I
  exact Matrix.rank_submatrix_le (A.map (Ideal.Quotient.mk I)) a b

theorem sum_embedding_le_sum_of_nonneg {α β : Type} [Fintype α] [Fintype β] (e : α ↪ β) (f : β → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ i, f (e i) ≤ ∑ x, f x := by
  classical
  rw [← Finset.sum_map Finset.univ e f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hf x)

theorem drop {L ι κ : Type} [Field L] [NumberField L] [Fintype ι] [Fintype κ] (A : Matrix κ ι (𝓞 L)) (u : κ → ℝ) (w : ι → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hw : ∀ b, 0 ≤ w b) (h : ∀ a b (σ : L →+* ℂ), ‖σ (A a b)‖ ≤ Real.exp (u a + w b))
    (Q : Finset (Ideal (𝓞 L))) (hQ : ∀ I ∈ Q, I.IsMaximal) :
    ∑ I ∈ Q, Real.log (Nat.card (𝓞 L ⧸ I)) / Module.finrank ℚ L * (((A.map (algebraMap (𝓞 L) L)).rank : ℝ) - rkI I A) ≤
      ∑ a, u a + ∑ b, w b + card ι * Real.log (card ι) := by
  classical
  have hinj : Function.Injective (algebraMap (𝓞 L) L) := FaithfulSMul.algebraMap_injective (𝓞 L) L
  obtain ⟨a, b, hab⟩ := exists_minor (A.map (algebraMap (𝓞 L) L))
  have hδL : algebraMap (𝓞 L) L (A.submatrix a b).det
      = ((A.map (algebraMap (𝓞 L) L)).submatrix a b).det := by
    rw [RingHom.map_det]; rfl
  have hδ : (A.submatrix a b).det ≠ 0 := by
    intro h0; apply hab; rw [← hδL, h0, map_zero]
  have hmem : ∀ I ∈ Q, (A.submatrix a b).det ∈ I ^ ((A.map (algebraMap (𝓞 L) L)).rank - rkI I A) := by
    intro I hI
    have h1 := det_mem I (hQ I hI) (A.submatrix a b)
    rw [Fintype.card_fin] at h1
    exact Ideal.pow_le_pow_right (Nat.sub_le_sub_left (rankModIdeal_submatrix_le I (hQ I hI) A a b) _) h1
  have hne : ∀ I ∈ Q, I ≠ ⊥ := fun I hI =>
    Ring.ne_bot_of_isMaximal_of_not_isField (hQ I hI) (NumberField.RingOfIntegers.not_isField (K := L))
  have hprod : (∏ I ∈ Q, I ^ ((A.map (algebraMap (𝓞 L) L)).rank - rkI I A)) ∣
      Ideal.span {(A.submatrix a b).det} := by
    have e1 := IsDedekindDomain.inf_pow_eq_prod_of_prime Q (fun I => I)
      (fun I => (A.map (algebraMap (𝓞 L) L)).rank - rkI I A)
      (fun I hI => Ideal.prime_of_isPrime (hne I hI) (hQ I hI).isPrime)
      (fun _ _ _ _ hij => hij)
    rw [Ideal.dvd_iff_le, ← e1]
    exact Finset.le_inf (fun I hI => (Ideal.span_singleton_le_iff_mem _).mpr (hmem I hI))
  have hNpos : ∀ I ∈ Q, 0 < Ideal.absNorm I := fun I hI =>
    Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hne I hI)
  have hle : (∏ I ∈ Q, Ideal.absNorm I ^ ((A.map (algebraMap (𝓞 L) L)).rank - rkI I A)) ≤
      Ideal.absNorm (Ideal.span {(A.submatrix a b).det}) := by
    apply Nat.le_of_dvd
    · apply Nat.pos_of_ne_zero
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hδ
    · have := map_dvd Ideal.absNorm hprod
      simpa only [map_prod, map_pow] using this
  have hspan : (Ideal.absNorm (Ideal.span {(A.submatrix a b).det}) : ℝ) =
      ∏ σ : L →ₐ[ℚ] ℂ, ‖σ ((A.submatrix a b).det : L)‖ := by
    rw [Ideal.absNorm_span_singleton, ← norm_prod, ← Algebra.norm_eq_prod_embeddings,
      ← Algebra.coe_norm_int, eq_ratCast, Rat.cast_intCast, Complex.norm_intCast, Nat.cast_natAbs,
      Int.cast_abs]
  have hσ : ∀ σ : L →ₐ[ℚ] ℂ, ‖σ ((A.submatrix a b).det : L)‖ ≤
      (((A.map (algebraMap (𝓞 L) L)).rank).factorial : ℝ) * Real.exp (∑ a, u a + ∑ b, w b) := by
    intro σ
    let f : 𝓞 L →+* ℂ := (σ.toRingHom).comp (algebraMap (𝓞 L) L)
    have e1 : σ ((A.submatrix a b).det : L) = ((A.submatrix a b).map f).det := by
      exact RingHom.map_det f (A.submatrix a b)
    rw [e1]
    refine (rankDrop_det_le ((A.submatrix a b).map f) (fun i => u (a i)) (fun j => w (b j))
      (fun i j => h _ _ σ.toRingHom)).trans ?_
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (add_le_add (sum_embedding_le_sum_of_nonneg a u hu) (sum_embedding_le_sum_of_nonneg b w hw))) (Nat.cast_nonneg _)
  have hd : Fintype.card (L →ₐ[ℚ] ℂ) = Module.finrank ℚ L := AlgHom.card ℚ L ℂ
  have hbound : (∏ I ∈ Q, (Ideal.absNorm I : ℝ) ^ ((A.map (algebraMap (𝓞 L) L)).rank - rkI I A)) ≤
      ((((A.map (algebraMap (𝓞 L) L)).rank).factorial : ℝ) * Real.exp (∑ a, u a + ∑ b, w b)) ^
        Module.finrank ℚ L := by
    have h1 : ((∏ I ∈ Q, Ideal.absNorm I ^ ((A.map (algebraMap (𝓞 L) L)).rank - rkI I A) : ℕ) : ℝ)
        ≤ (Ideal.absNorm (Ideal.span {(A.submatrix a b).det}) : ℝ) := by exact_mod_cast hle
    push_cast at h1
    rw [hspan] at h1
    refine h1.trans ?_
    rw [← hd, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun σ _ => norm_nonneg _) (fun σ _ => hσ σ)
  have hdpos : (0:ℝ) < Module.finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  have hlog : ∑ I ∈ Q, (((A.map (algebraMap (𝓞 L) L)).rank - rkI I A : ℕ) : ℝ) *
      Real.log (Ideal.absNorm I) ≤ Module.finrank ℚ L *
        (Real.log (((A.map (algebraMap (𝓞 L) L)).rank).factorial) + (∑ a, u a + ∑ b, w b)) := by
    have hpos : 0 < ∏ I ∈ Q, (Ideal.absNorm I : ℝ) ^ ((A.map (algebraMap (𝓞 L) L)).rank - rkI I A) :=
      Finset.prod_pos (fun I hI => pow_pos (Nat.cast_pos.mpr (hNpos I hI)) _)
    have := Real.log_le_log hpos hbound
    rw [Real.log_prod (fun I hI => (pow_pos (Nat.cast_pos.mpr (hNpos I hI)) _).ne')] at this
    simp only [Real.log_pow] at this
    rw [Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_exp] at this
    exact this
  have hc : (A.map (algebraMap (𝓞 L) L)).rank ≤ card ι := Matrix.rank_le_card_width _
  have hfac : Real.log (((A.map (algebraMap (𝓞 L) L)).rank).factorial) ≤ card ι * Real.log (card ι) := by
    have h1 : (((A.map (algebraMap (𝓞 L) L)).rank).factorial : ℝ) ≤
        (card ι : ℝ) ^ (A.map (algebraMap (𝓞 L) L)).rank := by
      exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hc _)
    calc Real.log (((A.map (algebraMap (𝓞 L) L)).rank).factorial)
        ≤ Real.log ((card ι : ℝ) ^ (A.map (algebraMap (𝓞 L) L)).rank) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _)) h1
      _ = (A.map (algebraMap (𝓞 L) L)).rank * Real.log (card ι) := Real.log_pow _ _
      _ ≤ card ι * Real.log (card ι) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.log_natCast_nonneg _)
  have hsum : ∑ I ∈ Q, Real.log (Nat.card (𝓞 L ⧸ I)) / Module.finrank ℚ L *
      (((A.map (algebraMap (𝓞 L) L)).rank : ℝ) - rkI I A) =
      (∑ I ∈ Q, (((A.map (algebraMap (𝓞 L) L)).rank - rkI I A : ℕ) : ℝ) *
        Real.log (Ideal.absNorm I)) / Module.finrank ℚ L := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro I hI
    rw [Nat.cast_sub (rankModIdeal_le_rank_map (algebraMap (𝓞 L) L) hinj I (hQ I hI) A), Ideal.absNorm_apply,
      Submodule.cardQuot_apply]
    ring
  rw [hsum, div_le_iff₀ hdpos]
  nlinarith [hlog, hfac, mul_le_mul_of_nonneg_left hfac hdpos.le]

end MumfordTateTateForms.N

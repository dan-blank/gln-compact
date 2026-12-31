import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.LaurentMatrices
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.CompactIntegration
import Functoriality.SmallRank.LFunctions.LocalFactors.ConeSum
import Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LC
open AdelicSymplecticBasics
theorem hc_mul {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℂ} (y : ι → ℂ) (k : ℤ) :
    hc (fun i => c * y i) k = c ^ k * hc y k := by
  unfold hc
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp only [Int.toNat_natCast, MvPolynomial.hsymm, map_sum, map_multiset_prod, Multiset.map_map,
      Function.comp_def, MvPolynomial.eval_X, Finset.mul_sum, zpow_natCast]
    exact Finset.sum_congr rfl fun s _ => by simp [Multiset.prod_map_mul]
  · simp
theorem zpow_sum' {ι : Type} {c : ℂ} (h : c ≠ 0) (s : Finset ι) (k : ι → ℤ) :
    c ^ ∑ i ∈ s, k i = ∏ i ∈ s, c ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ h, ih]
theorem schur_mul {n : ℕ} {c : ℂ} (h : c ≠ 0) (μ : Fin n → ℤ) (y : Fin n → ℂ) :
    schur μ (fun i => c * y i) = c ^ (∑ i, μ i) * schur μ y := by
  have : (Matrix.of fun i j : Fin n => hc (fun i => c * y i) (μ i - lastZ μ - i + j)) =
      Matrix.of fun i j => c ^ (μ i - lastZ μ - i) * (Matrix.of fun i j : Fin n => c ^ (j : ℤ) *
        (Matrix.of fun i j : Fin n => hc y (μ i - lastZ μ - i + j)) i j) i j := by
    ext i j; simp [hc_mul, zpow_add₀ h, mul_assoc]
  rw [schur, this, det_mul_column, det_mul_row, schur, Finset.prod_mul_distrib, mul_zpow,
    ← Finset.prod_zpow fun _ => c, ← zpow_sum' h, ← zpow_sum' h, ← zpow_sum' h]
  have e : ∑ i, μ i = ∑ _i : Fin n, lastZ μ + ∑ i, (μ i - lastZ μ - i) + ∑ i : Fin n, (i : ℤ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, zpow_add₀ h, zpow_add₀ h]; ring
theorem schur_zero {n : ℕ} (y : Fin n → ℂ) : schur 0 y = 1 := by
  have l : lastZ (0 : Fin n → ℤ) = 0 := by simp [lastZ]
  rw [schur, l, det_of_isUpperTriangular fun i j (h : j < i) => by
    have : ¬ i ≤ j := not_le.2 h
    simp [hc, this]]
  simp [hc]
theorem laurent_zpow {σ : Type} [Fintype σ] {q : ℝ} {G : (σ → ℂ) → ℂ} (h : Laurent q G)
    (h' : Laurent q fun z => (G z)⁻¹) (k : ℤ) : Laurent q fun z => G z ^ k := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using h.pow k
  · simpa using h'.pow k
theorem laurent_schur {σ : Type} [Fintype σ] {q : ℝ} {n : ℕ} {y : (σ → ℂ) → Fin n → ℂ}
    (h : ∀ i, Laurent q fun z => y z i) (h' : ∀ i, Laurent q fun z => (y z i)⁻¹) (μ) :
    Laurent q fun z => schur μ (y z) := by
  refine (laurent_zpow (laurent_finset_prod₂ _ fun i _ => h i) (by simpa using laurent_finset_prod₂ _ fun i _ => h' i) _).mul
    (IsLaurentMatrix.det fun i j => ?_)
  simp only [of_apply, hc]
  split_ifs
  · generalize MvPolynomial.hsymm (Fin n) ℂ _ = P
    induction P using MvPolynomial.induction_on with
    | C a => simpa using Laurent.const a
    | add p p' a b => simpa using a.add b
    | mul_X p i a => simpa using a.mul (h i)
  · exact Laurent.const 0
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem ly (𝔣 : Fam n v) (χ : 𝔣.Z) (μ) : Laurent (qv v) fun z => schur μ (𝔣.y χ z) :=
  laurent_schur (fun i => (Laurent.const _).mul (by
    simpa [powerPoint, Complex.cpow_neg] using Laurent.inv_var (one_lt_residueCard₇ v) (𝔣.β.blk i))) (fun i => by
    simpa [Fam.y, powerPoint, Complex.cpow_neg] using
      (Laurent.poly (q := qv v) (MvPolynomial.X (𝔣.β.blk i))).mul (Laurent.const (χ (𝔣.β.blk i))⁻¹)) μ
theorem IsCasselmanShalika.t {y} {W : GL (Fin n) (Fv F v) → ℂ} (h : IsCasselmanShalika ψ y W) (μ) :
    W (tμ n v μ) = if Antitone μ then (δnh v μ : ℂ) * schur μ y else 0 := by
  simpa using h 1 μ 1 (one_mem _) UniT.one
theorem stCSd (𝔣 : Fam n v) : DualCasselmanShalikaLaurent 𝔣 ψ := by
  intro _ hd
  refine ⟨fun y W hy h => ⟨⟨?_, fun k hk => funext fun g => ?_⟩, fun u μ k hk hu => ?_⟩,
    fun χ W' hχ h => ⟨fun a => ?_, fun z s a => ?_⟩⟩
  · have := IsCasselmanShalika.t h 0
    simpa [schur_zero, δnh, show Antitone (0 : Fin n → ℤ) from antitone_const] using this
  · obtain ⟨u, μ, k', hk', hu, rfl⟩ := iwasawa_GL g
    rw [rightTranslate_apply₂, mul_assoc _ k', h u μ _ (mul_mem hk' hk) hu, h u μ _ hk' hu]
  · have e : dSign n _ * starGL (u * tμ n v μ * k) = dSign n _ * starGL u * (dSign n _)⁻¹ *
        tμ n v (fun i => -μ i.rev) * (dSign n _ * starGL k) := by
      have : dSign n (Fv F v) * tμ n v (fun i => -μ i.rev) = tμ n v (fun i => -μ i.rev) * dSign n _ :=
        diagonalGL_comm₂ _ _
      simp only [starGL_mul, starGL_tμ, mul_assoc]
      rw [← mul_assoc (tμ _ _ _), ← this]; simp [mul_assoc]
    rw [dualWhittaker₂, e, h _ _ _ (mul_mem dSign_mem_integralGLSubgroup (starGL_mem_integralGLSubgroup.2 hk)) 
      (show UniT (dSign n _ * starGL u * (dSign n _)⁻¹) from hu.star.conj_diagonalGL _),
      superdiagonalSum_signDiagonal_conj, superdiagonalSum_starGL hu, neg_neg]
    have a : Antitone (fun i => -μ (Fin.rev i)) ↔ Antitone μ := ⟨fun h i j hij => by
      simpa using h (Fin.rev_le_rev.2 hij), fun h i j hij => by simpa using h (Fin.rev_le_rev.2 hij)⟩
    have d : δnh v (fun i => -μ (Fin.rev i)) = δnh v μ := by
      rw [δnh_eq, δnh_eq, ← Equiv.sum_comp Fin.revPerm]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
      rw [Nat.cast_sub i.2]; push_cast; ring
    simp only [a, d]
    split_ifs with hμ
    · rw [(hd μ y hμ hy).1]
    · rfl
  · obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL a
    simp only [fun z => h z u μ k hk hu]
    refine (Laurent.const _).mul ?_
    split_ifs
    · exact (Laurent.const _).mul (ly 𝔣 χ μ)
    · exact Laurent.const 0
  · obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL a
    have e : 𝔣.y χ (fun i => z i + s) = fun i => (qv v : ℂ) ^ (-s) * 𝔣.y χ z i := funext fun i => by
      simp only [Fam.y, neg_add, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ v))]; ring
    have d : ((‖(u * tμ n v μ * k).val.det‖ : ℝ) : ℂ) ^ s = ((qv v : ℂ) ^ (-s)) ^ ∑ i, μ i := by
      simp only [Units.val_mul, det_mul, norm_mul, hu.det, one_mul, norm_det_K hk, mul_one,
        norm_det_tμ]
      rw [← Real.rpow_intCast, ← Complex.cpow_mul_int, Complex.ofReal_cpow (residueCard_pos₃ v).le,
        ← Complex.cpow_mul] 
      · congr 1; push_cast; ring
      all_goals
        rw [← Complex.ofReal_log (residueCard_pos₃ v).le, ← Complex.ofReal_mul, Complex.ofReal_im]
        linarith [Real.pi_pos]
    rw [h _ u μ k hk hu, h _ u μ k hk hu, e, schur_mul (q_ne (one_lt_residueCard₇ v) _), d]
    split_ifs <;> ring
theorem sat_unique {𝔣 : Fam n v} {χ χ'} (h : 𝔣.IsSat χ) (h' : 𝔣.IsSat χ') : χ = χ' := by
  funext i
  obtain ⟨a, ha⟩ := 𝔣.β.surj i
  let t : 𝔣.β.B i → (Fv F v)ˣ := Pi.mulSingle ⟨a, ha⟩ (unif v)
  let g : GL (𝔣.β.B i) (Fv F v) :=
    ⟨diagonal fun j => (t j).val, diagonal fun j => ((t j)⁻¹).val, by simp, by simp⟩
  have d : g.val.det = (unif v).val := by
    simp only [g, det_diagonal, ← Units.coe_prod, t]; simp
  obtain ⟨x, hx⟩ := have := (𝔣.δ i).irr.1; exists_ne (0 : (𝔣.δ i).V)
  have := LinearMap.congr_fun ((h i g d).symm.trans (h' i g d)) x
  exact smul_left_injective ℂ hx (by simpa using this)
end SymplecticTransfer.LC
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LC
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem poly_le (μ : Fin n → ℤ) (h : Antitone μ) : ∏ i, ∏ j ∈ Finset.Ioi i, (1 + (μ i : ℝ) - μ j) ≤
    (1 + ∑ i, |(μ i : ℝ)|) ^ (2 * n * n) := by
  set S := ∑ i, |(μ i : ℝ)|
  have a : ∀ i, |(μ i : ℝ)| ≤ S := fun i =>
    Finset.single_le_sum (f := fun i => |(μ i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have p : ∀ i, ∀ j ∈ Finset.Ioi i, 0 ≤ 1 + (μ i : ℝ) - μ j := fun i j hj => by
    have : (μ j : ℝ) ≤ μ i := by exact_mod_cast h (Finset.mem_Ioi.1 hj).le
    linarith
  refine (Finset.prod_le_prod₀ (g := fun _ => (1 + S) ^ (2 * n))
    (fun i _ => Finset.prod_nonneg (p i)) fun i _ => ?_).trans (by simp [← pow_mul])
  refine (Finset.prod_le_prod₀ (g := fun _ => (1 + S) ^ 2) (p i) fun j _ => ?_).trans ?_
  · nlinarith [abs_le.1 (a i), abs_le.1 (a j)]
  · rw [Finset.prod_const, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ (by simpa using Finset.card_le_univ (Finset.Ioi i)))
theorem bd {m : ℕ} {𝒲 : Submodule ℂ (Sp (m + 1) (Fv F v) → ℂ)} {𝔣 : Fam (m + 1) v} {θ : ℝ}
    (hG : WhittakerBoundSp 𝒲 ψ) (hB : InSchurBd (m + 1)) (h1 : IsWhittakerModel₂ ψ 𝒲) (h2 : JacquetExponentBoundSp 𝒲 θ) {χ : 𝔣.Z}
    (hχ : ∀ i, ‖χ i‖ = 1) {W' : 𝔣.Z → _} (hW' : ∀ z, IsCasselmanShalika ψ (𝔣.y χ z) (W' z)) {W} (hW : W ∈ 𝒲)
    (k : Kv (m + 1) v) (Φ : SchwartzBruhatSpace (m + 1) v) {η : ℝ} (hη : 0 < η) (Y : ℝ) :
    ∃ u : (Fin (m + 1) → ℤ) → ℝ, Summable u ∧ ∀ μ, ∀ z : 𝔣.Z,
      (∀ i, (z i).re + 1 / 2 - θ ∈ Set.Ioo η Y) → ‖((qv v ^ ex _ μ : ℝ) : ℂ) *
        W (mS (tμ _ v μ) * k.1) * Φ.1 (eA _ _ ᵥ* (tμ _ v μ).val) * W' z (tμ _ v μ)‖ ≤ u μ := by
  obtain ⟨C, c, D, hC⟩ := hG θ h1 h2 W hW
  obtain ⟨B, hΦ⟩ := Φ.2.1.continuous.bounded_above_of_compact_support Φ.2.2
  obtain ⟨u, hu, hu'⟩ := coneSum m (D + 2 * (m + 1) * (m + 1)) c (qv v) η Y (one_lt_residueCard₇ v) hη
  have q0 := residueCard_pos₃ v
  refine ⟨fun μ => |C * B * u μ|, (hu.mul_left _).abs, fun μ z hz => ?_⟩
  obtain ⟨s, b⟩ := hC μ k.1 k.2
  by_cases h0 : W (mS (tμ _ v μ) * k.1) = 0
  · simp [h0]; positivity
  rw [IsCasselmanShalika.t (hW' z)]
  split_ifs with hμ
  swap
  · simp; positivity
  have ny : ∀ i, ‖𝔣.y χ z i‖ = qv v ^ (-(z (𝔣.β.blk i)).re) := fun i => by
    simp [Fam.y, hχ, Complex.norm_cpow_eq_rpow_re_of_pos q0]
  obtain ⟨π, hπ⟩ := hB μ (𝔣.y χ z) hμ fun i => norm_pos_iff.1 (by rw [ny]; positivity)
  have U := hu' μ (fun i => (s h0).2 _ _ (by simp)) (by rw [← lastZ_eq_apply_last m μ]; exact (s h0).1)
    (fun i => (z (𝔣.β.blk i)).re + 1 / 2 - θ) (fun i => ⟨(hz _).1.le, (hz _).2.le⟩) π
  have d0 : 0 < δnh v μ := by rw [δnh_eq]; positivity
  have d1 : 0 < δBh _ v μ := by rw [δBh_eq]; positivity
  have S0 : 0 < 1 + ∑ i, |(μ i : ℝ)| := by positivity
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hΦ 0)
  have C0 : 0 ≤ C := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (not_le.1 hc) d1)
      (Real.rpow_pos_of_pos q0 (θ * ∑ i, (μ i : ℝ)))) (pow_pos S0 D)
    linarith [norm_nonneg (W (mS (tμ _ v μ) * k.1))]
  have hs := hπ.trans (mul_le_mul_of_nonneg_right (poly_le μ hμ) (by positivity))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left U (mul_nonneg C0 B0)).trans (le_abs_self _))
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg d0.le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos q0 _).le]
  refine le_of_le_of_eq (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left b (by positivity)) (hΦ _)
    (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left hs d0.le) (by positivity)
    (by positivity)) ?_
  have e : ∏ i, (qv v ^ (-μ i : ℝ)) ^ ((z (𝔣.β.blk (π i))).re + 1 / 2 - θ) =
      (qv v ^ ex _ μ * δBh _ v μ * δnh v μ) * qv v ^ (θ * ∑ i, (μ i : ℝ)) *
        ∏ i, ‖𝔣.y χ z (π i)‖ ^ μ i := by
    simp only [δ_all, ny, ← Real.rpow_intCast, ← Real.rpow_mul q0.le, ← Real.rpow_sum_of_pos q0,
      ← Real.rpow_add q0, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  rw [e, pow_add]; ring
end SymplecticTransfer.LC
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LC
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem cum_injective (c : ℕ) : Function.Injective (cumulativeExponent (n := n) c) := fun a a' h => by
  funext j
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    have := congrFun h j
    simp only [cumulativeExponent, ← Finset.Ioi_insert, Finset.sum_insert Finset.notMem_Ioi_self] at this
    rw [Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_Ioi.1 hi)]] at this
    omega
theorem ex_cum_eq_sum (c : ℕ) (a : Fin n → ℕ) :
    ex n (cumulativeExponent c a) = ∑ i : Fin n, ((a i : ℝ) - c) * ex n (om n (i + 1)) := by
  simp only [ex, cumulativeExponent, om, Finset.mul_sum, Int.cast_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici j)) fun i _ hi => ?_]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have : (j : ℕ) < i + 1 := Nat.lt_succ_of_le (Fin.le_def.1 (Finset.mem_Ici.1 hi))
    simp only [this, if_true]; push_cast; ring
  · have : ¬ (j : ℕ) < i + 1 := fun h => hi (Finset.mem_Ici.2 (Nat.le_of_lt_succ h))
    simp [this]
theorem sum_fundamentalCoweight₂ (i : Fin n) : ∑ j, (om n (i + 1) j : ℝ) = i + 1 := by
  have : ∀ j, (om n (i + 1) j : ℝ) = if j ∈ Finset.Iic i then 1 else 0 := fun j => by
    simp only [om, Finset.mem_Iic, Nat.lt_succ_iff, Fin.le_def]; split_ifs <;> simp
  simp only [this, Finset.sum_ite_mem, Finset.univ_inter]; simp
theorem sgn_sgn (𝔣 : Fam n v) (du z) : sgn 𝔣 du (sgn 𝔣 du z) = z := by cases du <;> simp [sgn]
theorem laurent_comp_sign {𝔣 : Fam n v} (du) {G : 𝔣.Z → ℂ} (h : Laurent (qv v) G) :
    Laurent (qv v) fun z => G (sgn 𝔣 du z) := by
  cases du
  · exact h
  · exact laurent_comp_neg₂ (one_lt_residueCard₇ v) h
theorem ev_const {m : ℕ} (Φ : SchwartzBruhatSpace (m + 1) v) (c : ℕ) : ∃ N : ℕ, ∀ a ≥ N,
    Φ.1 (Pi.single (Fin.last m) (unif v ^ ((a : ℤ) - c)).val) = Φ.1 0 := by
  have h1 : Tendsto (fun a : ℕ => (unif v ^ ((a : ℤ) - c)).val) atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (unif v).val)
      (by rw [norm_unif]; exact inv_residueCard_lt_one₂ v)).mul_const (unif v ^ (-(c : ℤ))).val
    simpa [sub_eq_add_neg, _root_.zpow_add] using this
  have h2 := ((continuous_single (A := fun _ => Fv F v) (Fin.last m)).tendsto 0).comp h1
  rw [Pi.single_zero] at h2
  exact eventually_atTop.1 (h2.eventually (Φ.2.1.eventually_eq 0))
theorem core {m : ℕ} {𝒲 : Submodule ℂ (Sp (m + 1) (Fv F v) → ℂ)} {𝔣 : Fam (m + 1) v} {θ : ℝ}
    (hG : StMatG 𝒲 ψ) (hL : StMatGL 𝔣 ψ) (h1 : IsWhittakerModel₂ ψ 𝒲) (h2 : JacquetExponentBoundSp 𝒲 θ) (h3 : InAdm 𝔣)
    (h4 : InExpGL 𝔣) {Λ} (hΛ : 𝔣.Jac ψ Λ) (du) {W} (hW : W ∈ 𝒲) (k : Kv (m + 1) v)
    (Φ : SchwartzBruhatSpace (m + 1) v) {ξ} (hξ : 𝔣.Flat ξ) :
    let t := fun z μ => ((qv v ^ ex _ μ : ℝ) : ℂ) * W (mS (tμ _ v μ) * k.1) *
        Φ.1 (eA _ _ ᵥ* (tμ _ v μ).val) * Λ (sgn 𝔣 du z) (rt (signedDualTwist du (tμ _ v μ)) (ξ (sgn 𝔣 du z)))
    ∃ P Q, Laurent (qv v) P ∧ Laurent (qv v) Q ∧ ∀ z ∈ shiftedOrthantTubeDomain _ θ, Q z ≠ 0 ∧ Summable (t z) ∧
      (∑' μ, t z μ) * Q z = P z := by
  intro t
  obtain ⟨c1, hc1⟩ := hG θ h1 h2 W hW
  obtain ⟨c2, hc2⟩ := hL h3 h4 Λ hΛ du ξ hξ
  obtain ⟨D, U, l, u, -, hU, hW'⟩ := hc1 _ (le_max_left c1 c2)
  obtain ⟨D', U', l', u', -, L1, L2, L3, hU', hξ'⟩ := hc2 _ (le_max_right c1 c2)
  generalize max c1 c2 = c at *
  have q0 := residueCard_pos₃ v
  let x : Fin (m + 1) → ℂ := fun i => (qv v ^ ex _ (om (m + 1) (i + 1)) : ℝ)
  let C : ℂ := (qv v ^ (∑ i : Fin (m + 1), -(c : ℝ) * ex _ (om (m + 1) (i + 1))) : ℝ)
  let φ : Fin (m + 1) → ℕ → ℂ := fun i a => if i = Fin.last m then
    Φ.1 (Pi.single (Fin.last m) (unif v ^ ((a : ℤ) - c)).val) else 1
  obtain ⟨P, Q, hP, hQ, H⟩ := ser (q := qv v) (φ := φ) (U := shiftedOrthantTubeDomain _ θ)
    (T := fun i z => x i • U i ⊗ₖ U' i (sgn 𝔣 du z))
    (l := fun z p => (C * l p.1) * l' (sgn 𝔣 du z) p.2)
    (v := fun z p => u k p.1 * u' 1 (sgn 𝔣 du z) p.2) (fun i => by
      by_cases hi : i = Fin.last m
      · obtain ⟨N, hN⟩ := ev_const Φ c
        exact ⟨N, _, fun a ha => by simp only [φ, hi, if_true]; exact hN a ha⟩
      · exact ⟨0, 1, fun a _ => by simp [φ, hi]⟩)
    (fun i => IsLaurentMatrix.smul (Laurent.const _) fun j j' => (Laurent.const _).mul (laurent_comp_sign du (L1 i j.2 j'.2)))
    (fun j => (Laurent.const _).mul (laurent_comp_sign du (L2 _)))
    (fun j => (Laurent.const _).mul (laurent_comp_sign du (L3 _ _))) (fun z hz i => by
      obtain ⟨η, η0, hη⟩ := Pi.exists_forall_pos_add_lt hz
      have d0 : ∀ μ : Fin (m + 1) → ℤ, 0 < δnh v μ := fun μ => by rw [δnh_eq]; positivity
      refine kron_sum _ _ _ (β := δnh v (om (m + 1) (i + 1)) *
        qv v ^ (-(((i : ℕ) + 1 : ℝ) * (-1 / 2 + θ + η))))
        (by rw [δBh_eq]; positivity) (mul_pos (d0 _) (by positivity)) (hU i) (fun e he => ?_) ?_
      · obtain ⟨I, hI, he⟩ := hU' i _ e he
        refine he.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
          (one_lt_residueCard₇ v).le (neg_le_neg ?_)) (d0 _).le)
        rw [sgn_sgn]
        have := Finset.card_nsmul_le_sum I (fun a => (z (𝔣.β.blk a)).re) _ fun a _ => (hη _).le
        rw [hI, nsmul_eq_mul] at this
        push_cast at this; exact this
      · have e := δ_all (v := v) (om (m + 1) (i + 1))
        rw [sum_fundamentalCoweight₂] at e
        simp only [x, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos q0 _).le]
        rw [← mul_assoc, ← mul_assoc, mul_right_comm _ _ (δnh _ _), e, ← Real.rpow_add q0,
          ← Real.rpow_add q0]
        refine Real.rpow_lt_one_of_one_lt_of_neg (one_lt_residueCard₇ v) ?_
        have : (0 : ℝ) < (i : ℕ) + 1 := by positivity
        nlinarith [mul_pos this η0])
  refine ⟨P, Q, hP, hQ, fun z hz => ?_⟩
  obtain ⟨a1, a2, a3⟩ := H z hz
  have z0 : ∀ μ ∉ Set.range (cumulativeExponent c), t z μ = 0 := fun μ hμ => by
    simp only [t]; rw [(hW' k).2 μ fun a ha => hμ ⟨a, ha.symm⟩]; simp
  have e : ∀ a : Fin (m + 1) → ℕ, (∏ i, φ i (a i)) * ((fun p : Fin D × Fin D' => (C * l p.1) *
      l' (sgn 𝔣 du z) p.2) ⬝ᵥ (List.ofFn fun i => (x i • U i ⊗ₖ U' i (sgn 𝔣 du z)) ^ a i).prod *ᵥ
      fun p => u k p.1 * u' 1 (sgn 𝔣 du z) p.2) = t z (cumulativeExponent c a) := fun a => by
    have b1 := (hξ' (sgn 𝔣 du z) 1).1 a
    rw [OneMemClass.coe_one, mul_one] at b1
    have b2 : ∏ i, φ i (a i) = Φ.1 (eA _ _ ᵥ* (tμ _ v (cumulativeExponent c a)).val) := by
      rw [eA_vecMul_torus_eq_single, Finset.prod_eq_single (Fin.last m) (fun i _ hi => by simp [φ, hi]) (by simp)]
      have : Finset.Ici (Fin.last m) = {Fin.last m} := Finset.Ici_top
      simp [φ, cumulativeExponent, this]
    have b3 : ((qv v ^ ex _ (cumulativeExponent c a) : ℝ) : ℂ) = C * ∏ i, x i ^ a i := by
      simp only [C, x, ← Complex.ofReal_pow, ← Complex.ofReal_prod, ← Complex.ofReal_mul,
        ← Real.rpow_mul_natCast q0.le, ← Real.rpow_sum_of_pos q0, ← Real.rpow_add q0,
        ← Finset.sum_add_distrib, ex_cum_eq_sum]
      exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ => by ring))
    simp only [t, smul_pow, kron_pow, ofFn_smul, kron_ofFn, smul_mulVec, dotProduct_smul]
    rw [kron_dot _ _ (fun j => C * l j), b1, (hW' k).1 a, b2, b3]
    have : ∀ y, (fun j => C * l j) ⬝ᵥ y = C * (l ⬝ᵥ y) := fun y => smul_dotProduct C l y
    rw [this, smul_eq_mul]; ring
  simp only [e] at a2 a3
  refine ⟨a1, ((cum_injective c).summable_iff z0).1 a2, ?_⟩
  rw [← a3, (cum_injective c).tsum_eq (Function.support_subset_iff'.2 z0)]
end SymplecticTransfer.LC
end
end

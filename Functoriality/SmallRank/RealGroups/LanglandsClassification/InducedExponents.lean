import Functoriality.SmallRank.RealGroups.LanglandsClassification.KSections
import Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Functoriality.SmallRank.RealGroups.LanglandsClassification.VanishingMoments
import Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Functoriality.SmallRank.RealGroups.LanglandsClassification.StandardModuleCoefficients
import Functoriality.SmallRank.RealGroups.LanglandsClassification.ComplexStandardModules
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Twisting
import Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Statement
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.P
open SymplecticTransfer (rt URep)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors LocalHarmonicAnalysis.Lr.G
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ χ' : Fin n → 𝕜 → ℂ} {P P' : Submodule ℂ (G 𝕜 n → ℂ)}
theorem cf1 (q : ∀ a, IsQuasiCharacter₂ (χ a)) {f₀ f} (h0 : f₀ ∈ PrincipalSeriesSubmodule₂ χ) (h : f ∈ PrincipalSeriesSubmodule₂ χ) :
    Coef (fun a x => (χ a x)⁻¹) fun g => pr f₀ f g⁻¹ := by
  obtain ⟨v, a, b, c, -⟩ := (ext n).2.2 (fun a x => (χ a x)⁻¹) (fun g => conj (f₀ g)) (fun a => L.qc_inv (q a))
    fun t ht tt k hk => by
      rw [show f₀ (t * k) = cB χ t * f₀ k from h0.2.2 t k tt, map_mul, cB, map_prod]
      congr 1
      refine prod_congr rfl fun a _ => ?_
      rw [L.tri_K ht tt, Complex.inv_def, Complex.normSq_eq_norm_sq, (q a).un _ (L.tri_K ht tt a)]; simp
  have c := c (Complex.continuous_conj.comp (continuous_of_smoothG h0.1))
  have c' := continuous_of_smoothG h.1
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  refine ⟨MaximalCompactGL 𝕜 n, _, inferInstance, inferInstance, _, inferInstance, hm _, Subtype.val, fun y g => f y * v g,
    inferInstance, continuous_subtype_val, fun y => y.2, by unfold Function.uncurry; fun_prop,
    fun y p g hp => by simp only [a p g hp]; ring, fun g => ?_⟩
  have := inv n _ (by fun_prop) (L.inDualPrincipalSeries_of_eqv_inv q h.2.2 a g⁻¹ 1) g
  simp only [mul_inv_cancel_right, mul_one] at this
  simp only [this, pr]
  congr 1; funext k; rw [b k k.2, mul_comm]
theorem comm {σ : URep (G 𝕜 n)} {a : σ.E} (ha : a ≠ 0) (q : ∀ a, IsQuasiCharacter₂ (χ a)) (q' : ∀ a, IsQuasiCharacter₂ (χ' a)) (l : P ≤ PrincipalSeriesSubmodule₂ χ)
    (l' : P' ≤ PrincipalSeriesSubmodule₂ χ') (g : IsGK P) (g' : IsGK P') (h : Maps (MonoidHom.id _) P (MatrixCoefficientModule σ a))
    (h' : Maps (MonoidHom.id _) P' (MatrixCoefficientModule σ a)) :
    ∃ F, F ≠ 0 ∧ Coef (fun a x => (χ a x)⁻¹) F ∧ Coef (fun a x => (χ' a x)⁻¹) F := by
  obtain ⟨T, t, f, hf, f0⟩ := h
  obtain ⟨T', t', t0'⟩ := h'
  obtain ⟨u, hu⟩ := (t f hf).1
  have u0 : u.1 ≠ 0 := fun e => f0 (by rw [← hu, show u = 0 from Subtype.ext e, map_zero])
  obtain ⟨p, hp, e⟩ := standardModule_coefficients ext inv n σ a χ P T ha q l g t u
  obtain ⟨p', hp', e'⟩ := standardModule_coefficients ext inv n σ a χ' P' T' ha q' l' g' t' u
  obtain ⟨f', hf', r⟩ := onto g' (irrGK_range_coefficient σ ch1 ha) t' t0' _ ⟨u, rfl⟩
  refine ⟨_, fun z => u0 ?_, cf1 q (l hp) (l hf), ?_⟩
  · have := congrFun z 1
    rw [inv_one, ← e f hf u hu.symm, show σ.ρ 1 u.1 = u.1 from (ur σ).one _] at this
    simpa using this
  · simp only [← e f hf u hu.symm, e' f' hf' u r]
    exact cf1 q' (l' hp') (l' hf')
theorem isGK_map_mulFn (c : G 𝕜 n →* ℂ) (s : SmoothG c) (g : IsGK P) : IsGK (P.map (mulFn c)) := by
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨smoothG_mul s (g f hf).1, finiteUnder_mul_of_finiteUnder (BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem (ℂ ∙ ⇑c) fun k _ => Submodule.mem_span_singleton.2
    ⟨c k, funext fun x => by simp [rt, mul_comm]⟩) (g f hf).2.1, fun k hk => ⟨c k • rt k f,
      P.smul_mem _ ((g f hf).2.2.1 k hk), funext fun x => by simp [rt, mulFn]; ring⟩, fun X =>
    ⟨lD X c 1 • f + lD X f, add_mem (P.smul_mem _ hf) ((g f hf).2.2.2 X), funext fun x => (lD_eq_of_hasDerivAt ?_).symm⟩⟩
  refine ((((hasDerivAt_lD_of_smoothG s X 1).const_mul (c x)).mul (hasDerivAt_lD_of_smoothG (g f hf).1 X x)).congr_of_eventuallyEq
    (.of_forall fun t => ?_)).congr_deriv ?_
  · simp [mulFn]
  · simp [mulFn, expG_zero]; ring
theorem qcR (e u) : IsQuasiCharacter₂ (chR e u) := ⟨by simp [chR], fun x y _ _ => by simpa only [realCharHom_apply] using (realCharHom e u).map_mul x y,
  (funext (realCharHom_apply e u) :) ▸ contDiffOn_realCharHom e u, fun x h => by
    rcases (abs_eq zero_le_one).1 h with h | h <;> simp [chR, h]⟩
theorem exists_submodule_maps_untwist {σ : URep (G ℝ n)} {a : σ.E} {s : ℂ} {e : Fin n → ℕ} {u : Fin n → ℂ} {P : Submodule ℂ (G ℝ n → ℂ)}
    (l : P ≤ PrincipalSeriesSubmodule₂ fun i => chR (e i) (u i)) (g : IsGK P) (h : Maps (MonoidHom.id _) P
      (LinearMap.range (cf σ (fun g => Complex.exp (s * Real.log ‖g.val.det‖)) a))) :
    ∃ Q ≤ PrincipalSeriesSubmodule₂ fun i => chR (e i) (u i - s), IsGK Q ∧ Maps (MonoidHom.id _) Q (MatrixCoefficientModule σ a) := by
  have E : ∀ (s : ℂ) (g : G ℝ n), charCompDet (realCharHom 0 s) g = Complex.exp (s * Real.log ‖g.val.det‖) := fun s g => by
    rw [cdet_apply_eq_det, realCharHom_apply, chR, ofReal_cpow_eq_exp_log (abs_pos.2 g.det_ne_zero)]; simp [mul_comm]
  have q : ∀ g : G ℝ n, charCompDet (realCharHom 0 (-s)) g * charCompDet (realCharHom 0 s) g = 1 := fun g => by
    rw [E, E, ← Complex.exp_add]; simp
  have k := isGK_map_mulFn (charCompDet (realCharHom 0 (-s))) (smoothG_cdet (contDiffOn_realCharHom _ _)) g
  refine ⟨_, ?_, k, maps_mul (charCompDet (realCharHom 0 (-s))) (charCompDet (realCharHom 0 s)) q (smoothG_cdet (contDiffOn_realCharHom _ _)) (smoothG_cdet (contDiffOn_realCharHom _ _))
    (charCompDet (realCharHom 0 (-s))) (fun _ => rfl) (tw_mem fun g => E s g ▸ q g) (fun f hf => (k f hf).1) ?_
    (fun f hf => ⟨f, hf, rfl⟩) h⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact mem_prin_congr (fun i x hx => by
      rw [realCharHom_apply, chR_mul _ _ _ _ hx, zero_add, neg_add_eq_sub]) (cdet_mul_mem_prin (contDiffOn_realCharHom 0 (-s)) (l hf))
  · rintro _ ⟨f, hf, rfl⟩
    rwa [show ⇑(charCompDet (realCharHom 0 s)) * mulFn (charCompDet (realCharHom 0 (-s))) f = f from funext fun x =>
      (mul_assoc _ _ _).symm.trans (by rw [mul_comm (charCompDet _ x), q, one_mul])]
theorem parity_count_EU_eq_PC {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} (ε) (a0 : ∀ i, Fintype.card (β.B i) = (a i).1.dim) (z : ℂ) :
    ∑ i, (if ∃ m : ℤ, (InducingCharacterData β a ε i).2 + (InducingCharacterData β a ε i).1 = z + 2 * m then 1 else 0) = ArchimedeanBaseChange.InducingCharacterParityCount (univ.val.map a) z := by
  refine (sum_inducingCharacterData_eq_sum_blocks ε a0 fun _ p => if ∃ m : ℤ, p.2 + p.1 = z + 2 * m then 1 else 0).trans ?_
  rw [ArchimedeanBaseChange.InducingCharacterParityCount, Multiset.map_map]
  refine sum_congr rfl fun b _ => ?_
  rw [Function.comp_apply]
  generalize ε b = d
  rcases a b with ⟨c | ⟨k, t⟩, x⟩
  · rfl
  simp only [GG]
  generalize (k : ℕ) = k
  generalize x + t * Complex.I = w
  by_cases h : ∃ m : ℤ, w + (k : ℂ) / 2 = z + m
  · rw [if_pos h]
    obtain ⟨j, h⟩ := h
    have A (i : ℤ) (y : ℂ) (e : y = z + i) : (∃ m : ℤ, y = z + 2 * m) ↔ i % 2 = 0 :=
      ⟨fun ⟨m, q⟩ => by
        have : i = 2 * m := by exact_mod_cast add_left_cancel (e.symm.trans q)
        omega, fun q => ⟨i / 2, by
          have : (i : ℂ) = ((2 * (i / 2) : ℤ) : ℂ) := congrArg _ (by omega)
          rw [e, this]; push_cast; congr 3⟩⟩
    simp only [A (j + k + 1 + d) (w + k / 2 + (k + 1 + d : ℕ)) (by push_cast; linear_combination h),
      A (j - k + d) (w - k / 2 + d) (by push_cast; linear_combination h)]
    split_ifs <;> omega
  · rw [if_neg h, if_neg fun ⟨m, q⟩ => h ⟨2 * m - (k + 1 + d), by push_cast at q ⊢; linear_combination q⟩,
      if_neg fun ⟨m, q⟩ => h ⟨2 * m + k - d, by push_cast at q ⊢; linear_combination q⟩]
theorem std_le (β : SymplecticTransfer.Blocks n) (a ε) : realStandardModule β a ε ≤ PrincipalSeriesSubmodule₂ fun i => chR (InducingCharacterData β a ε i).1 (InducingCharacterData β a ε i).2 :=
  Submodule.span_le.2 fun _ h => (funext (realInducingCharacter_eq_realCharacter β a ε) :) ▸ h.1
end LocalHarmonicAnalysis.Lr.P

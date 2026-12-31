import ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.ConductorSplitting
import ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_l4n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L4

variable {k : Fld} [NumberField k] [IsCMField k]

theorem q_one_le (v : RamanujanSelberg.Pl k) : (1 : ℝ) ≤ RamanujanSelberg.q v := by
  have h : Ideal.absNorm v.asIdeal ≠ 0 := by rw [_root_.Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  unfold RamanujanSelberg.q
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem one_le_finprod_real {ι : Type} (f : ι → ℝ) (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ᶠ i, f i := by
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod f hf]
    calc (1 : ℝ) = ∏ _i ∈ hf.toFinset, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => h i
  · rw [finprod_of_infinite_mulSupport hf]

theorem one_le_prod_real {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  calc (1 : ℝ) = ∏ _i ∈ s, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => h i

theorem one_le_mprod (s : Multiset ℂ) : (1 : ℝ) ≤ (s.map fun z => 1 + ‖z‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have : (1 : ℝ) ≤ 1 + ‖a‖ := by linarith [norm_nonneg a]
    nlinarith

theorem one_le_finiteConductor (f : RamanujanSelberg.Form k) : 1 ≤ finiteConductor f :=
  one_le_finprod_real _ fun v => one_le_pow₀ (q_one_le v)

theorem one_le_archimedeanConductor (f : RamanujanSelberg.Form k) : 1 ≤ archimedeanConductor f :=
  one_le_prod_real _ _ fun τ => one_le_mprod _

theorem one_le_configuration_finiteConductor {m : ℕ} (π : Fin m → Form k) : 1 ≤ CcF π :=
  one_le_prod_real _ _ fun a => one_le_finiteConductor _

theorem one_le_configuration_archConductor {m : ℕ} (π : Fin m → Form k) (t : Fin m → ℝ) : 1 ≤ CcI π t :=
  one_le_prod_real _ _ fun a => by
    have h1 := one_le_archimedeanConductor (π a).out.1
    have h2 : (1 : ℝ) ≤ 1 + |t a| := by linarith [abs_nonneg (t a)]
    nlinarith

theorem Cc_eq {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
    {m : ℕ} (π : Fin m → (base T).Form) (t : Fin m → ℝ) : Cc π t = CcF (k := k) π * CcI (k := k) π t := by
  unfold Cc CcF CcI
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  show ArtinGalois.AutomorphicAnalyticInputs.cond (π a).out.1 * (1 + |t a|) = _
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond finiteConductor archimedeanConductor
  ring

theorem split_pow (a b s sF sI : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : 0 ≤ s) (hF : 2 * s ≤ sF) (hI : 2 * s ≤ sI) :
    (a * b) ^ s ≤ a ^ sF + b ^ sI := by
  rw [Real.mul_rpow (by linarith) (by linarith)]
  have h1 : a ^ (2 * s) ≤ a ^ sF := Real.rpow_le_rpow_of_exponent_le ha hF
  have h2 : b ^ (2 * s) ≤ b ^ sI := Real.rpow_le_rpow_of_exponent_le hb hI
  have e1 : a ^ (2 * s) = (a ^ s) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (by linarith)]; norm_num
  have e2 : b ^ (2 * s) = (b ^ s) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (by linarith)]; norm_num
  have p1 : 0 ≤ a ^ s := Real.rpow_nonneg (by linarith) _
  have p2 : 0 ≤ b ^ s := Real.rpow_nonneg (by linarith) _
  nlinarith [sq_nonneg (a ^ s - b ^ s)]

theorem WX_le_WXw_add_WXw {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
    (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) (s sF sI : ℝ) (hs : 0 ≤ s) (hF : 2 * s ≤ sF) (hI : 2 * s ≤ sI) (x : ArtinGalois.Pair.Dat k) :
    SpectralDataWeight T Sg r s x ≤ WXw T Sg r (fun c _ => CcF c.2.1 ^ sF) x + WXw T Sg r (fun c u => CcI c.2.1 u ^ sI) x := by
  unfold SpectralDataWeight WXw
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun c => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [← mul_add]
  refine mul_le_mul' le_rfl ?_
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg (by linarith [one_le_configuration_finiteConductor (k := k) c.2.1]) _)
    (Real.rpow_nonneg (by linarith [one_le_configuration_archConductor (k := k) c.2.1 u.1]) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Cc_eq T]
  exact split_pow _ _ _ _ _ (one_le_configuration_finiteConductor _) (one_le_configuration_archConductor _ _) hs hF hI

theorem T_one_le (Tw : Tower2 k) (e : ℕ) : 1 ≤ Tw.T e :=
  one_le_prod_real _ _ fun w => one_le_pow₀ (q_one_le w)

theorem X_one_le (Tw : Tower2 k) (e : ℕ) : 1 ≤ Tw.X e := one_le_pow₀ (T_one_le Tw e)

theorem Q_pos (t : ValuationSlice k) : 0 < t.Q :=
  Finset.prod_pos fun v _ => zpow_pos (by linarith [q_one_le v.1]) _

theorem bd_mono (K K' C C' O O' M Tv X Q D E : ℝ) (hK' : 0 ≤ K') (hK : K ≤ K') (hC : C ≤ C') (hO : O ≤ O')
    (hM : 0 ≤ M) (hT : 1 ≤ Tv) (hX : 1 ≤ X) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    K * Tv ^ (C * M) * X ^ O * max 1 Q ^ O * D * E ≤ K' * Tv ^ (C' * M) * X ^ O' * max 1 Q ^ O' * D * E := by
  have h1 : Tv ^ (C * M) ≤ Tv ^ (C' * M) := Real.rpow_le_rpow_of_exponent_le hT (mul_le_mul_of_nonneg_right hC hM)
  have h2 : X ^ O ≤ X ^ O' := Real.rpow_le_rpow_of_exponent_le hX hO
  have h3 : max 1 Q ^ O ≤ max 1 Q ^ O' := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hO
  have p1 : 0 ≤ Tv ^ (C * M) := Real.rpow_nonneg (by linarith) _
  have p2 : 0 ≤ X ^ O := Real.rpow_nonneg (by linarith) _
  have p3 : 0 ≤ max 1 Q ^ O := Real.rpow_nonneg (by linarith [le_max_left 1 Q]) _
  have p1' : 0 ≤ Tv ^ (C' * M) := Real.rpow_nonneg (by linarith) _
  have p2' : 0 ≤ X ^ O' := Real.rpow_nonneg (by linarith) _
  have step : K * Tv ^ (C * M) * X ^ O * max 1 Q ^ O ≤ K' * Tv ^ (C' * M) * X ^ O' * max 1 Q ^ O' := by
    rcases le_total K 0 with hK0 | hK0
    · have : K * Tv ^ (C * M) * X ^ O * max 1 Q ^ O ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hK0 p1) p2) p3
      exact this.trans (by positivity)
    · gcongr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right step hD) hE

theorem P_zero {r : ℕ} (Zf : Fix k r) : Zf.P 0 = 0 := by
  funext x
  simp [Fix.P]

end ArtinGaloisProofs.a12_l4n

import Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.SphericalWhittaker
import Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaMultiplicativity
import Functoriality.SmallRank.Statements.LocalCoefficients.Defs
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaComparison
import Functoriality.SmallRank.LFunctions.GammaStability.UnramifiedPrincipalSeries
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
noncomputable section
namespace RankinSelbergTheory.LocalTestVectors
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph LocalHarmonicAnalysis.GelfandKazhdan AutomorphicRepresentationsGL LocalHarmonicAnalysis.WeilRepresentationPresentation
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding ext GG WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open Polynomial
variable {F : Type} [Field F] [NumberField F] {n m j : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {ρ : Rp (GLv (Fin n) v)} {ρ' : Rp (GLv (Fin m) v)} {W : GLv (Fin n) v → ℂ} {W' : GLv (Fin m) v → ℂ}
  {χ : AddChar (Fv F v) Circle}
theorem exists_testVector_lowerRank_of_whittakerType (S : IsIrreducibleGeneric₂ ρ ψ) (S' : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ' ψ⁻¹) (hj : m + j < n) (hc : Continuous χ) (h1 : χ ≠ 1) (h' : W' ∈ Wh ρ' ψ⁻¹)
    (e' : W' 1 = 1) : ∃ W ∈ Wh ρ ψ, One (fJ χ j W W') := by
  obtain ⟨Λ, T0⟩ := id S
  have T := WhittakerTypeLFactors.whittakerTypeFunctional_of_mirabolic T0
  obtain ⟨Λ', T'⟩ := id S'
  obtain ⟨y', rfl⟩ := T'.wh.1 h'
  have hm : m < n := by omega
  obtain ⟨R, -, hR, -⟩ := WhittakerTypeLFactors.ex_R T T'
  obtain ⟨y0, G, -⟩ := WhittakerTypeLFactors.res_all T T' (y1' := y') (by simpa [Wf] using e') (k := m) (fun j _ _ => hR j) hm le_rfl
  simp only [emb_self] at G
  obtain ⟨a, o⟩ := one_of (WhittakerTypeLFactors.convergent_f0 T T' hm (y0, y')) G
  obtain ⟨W, b, c⟩ := S.conv hj (smul_mem_whittakerModel (T0.wh.2 ⟨y0, rfl⟩) (a * ((selfDualVolume₂ χ ^ (j * m) : ℝ) : ℂ)⁻¹))
  refine ⟨W, b, ?_⟩
  convert o using 2 with g
  have := Ja.selfDualVolume_pow_ne_zero hc h1 (j * m)
  simp only [fJ, c, f0, Pi.smul_apply, smul_eq_mul]; field_simp
theorem exists_testVector_equalRank_of_whittakerType {ρ' : Rp (GLv (Fin n) v)} {W'} (hn : 0 < n) (S : IsIrreducibleGeneric₂ ρ ψ) (S' : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ' ψ⁻¹) (h' : W' ∈ Wh ρ' ψ⁻¹)
    (e' : W' 1 = 1) : ∃ W ∈ Wh ρ ψ, ∃ Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v, One fun g => W g * W' g * Φ (eA n _ ᵥ* g.val) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Λ, T0⟩ := S
  have T := WhittakerTypeLFactors.whittakerTypeFunctional_of_mirabolic T0
  obtain ⟨Λ', T'⟩ := S'
  obtain ⟨y', rfl⟩ := T'.wh.1 h'
  obtain ⟨R, -, hR, -⟩ := WhittakerTypeLFactors.ex_R T T'
  have R0 := WhittakerTypeLFactors.res_all T T' (y1' := y') (by simpa [Wf] using e') (k := n) (fun j _ _ => hR j) (Nat.lt_succ_self n) (Nat.le_succ n)
  obtain ⟨y0, φ0, G, -⟩ := WhittakerTypeLFactors.res_top T.s T'.s T.w T'.w (hR _) R0
  obtain ⟨a, o⟩ := one_of (WhittakerTypeLFactors.convergent_fE T T' (y0, y', φ0)) G
  refine ⟨_, smul_mem_whittakerModel (T0.wh.2 ⟨y0, rfl⟩) a, _, φ0.2, ?_⟩
  convert o using 2 with g
  simp only [MirabolicRankinSelberg.fE, Pi.smul_apply, smul_eq_mul, mul_assoc]
section tw
open Ld
theorem sgn_tw {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι v)) (a : ℂ) : centralCharacterNegOne (ρ.tw a) = centralCharacterNegOne ρ := by
  have e : (ρ.tw a).π (Matrix.GeneralLinearGroup.scalar ι (-1)) = ρ.π (Matrix.GeneralLinearGroup.scalar ι (-1)) := by
    show (‖(Matrix.GeneralLinearGroup.scalar ι (-1 : (Fv F v)ˣ)).val.det‖ : ℂ) ^ a • ρ.π _ = _
    have : ‖(Matrix.GeneralLinearGroup.scalar ι (-1 : (Fv F v)ˣ)).val.det‖ = 1 := by
      simp [Matrix.GeneralLinearGroup.scalar, det_neg]
    rw [this]; simp
  simp only [centralCharacterNegOne, e]
  rfl
theorem tilde_detTwist (a : ℂ) (W : GLv (Fin m) v → ℂ) : tilde (tf a W) = tf (-a) (tilde W) := funext fun g => by
  rw [tilde_eq, tf, tf, tilde_eq]
  exact congrArg (· * W _) (RankinSelbergGammaFactors.X.nd_Jn_mul_invT a g)
theorem localZetaIntegral_detTwist (j : ℕ) (b) (W : GLv (Fin n) v → ℂ) (W' : GLv (Fin m) v → ℂ) :
    PsiJ χ j W (tf b W') = fun s => PsiJ χ j W W' (s + b) := funext fun s =>
  congrArg intN (funext fun h => by
    simp only [tf]
    rw [show s + b - ((n : ℂ) - m) / 2 = b + (s - ((n : ℂ) - m) / 2) by ring, Complex.cpow_add _ _ (SymplecticTransfer.E2.norm_det_ne_zero_complex h)]; ring)
theorem sh_sh (c d : ℂ) (P : ℂ[X]) : sh v c (sh v d P) = sh v (c + d) P := by
  have q := q0 (v := v)
  simp only [sh, Polynomial.comp_assoc]
  congr 1
  simp only [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul]
  rw [neg_add, Complex.cpow_add _ _ q, mul_comm ((qv v : ℂ) ^ (-c))]
theorem sh_zero (P : ℂ[X]) : sh v 0 P = P := by simp [sh]
theorem sh_cancel (a : ℂ) (P : ℂ[X]) : sh v (-a) (sh v a P) = P := by rw [sh_sh, neg_add_cancel, sh_zero]
theorem le_tw (hm : m < n) (a : ℂ) {P Pd ε} (L : LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε) :
    LEpsilonFactorsOfLt ρ (ρ'.tw a) ψ (sh v a P) (sh v (-a) Pd) (fun s => ε (s + a)) := by
  refine ⟨lFactorGenerator_shift a (Set.ext fun Ψ => ?_) L.1, lFactorGenerator_shift (-a) (Set.ext fun Ψ => ?_) L.2.1, fun W hW W'' hW'' e e' q q' s => ?_⟩
  · constructor
    · rintro ⟨W, hW, _, h', rfl⟩
      rw [whittakerModel_twist] at h'
      obtain ⟨W', h', rfl⟩ := h'
      exact ⟨_, ⟨W, hW, W', h', rfl⟩, (localZetaIntegral_detTwist 0 a W W').symm⟩
    · rintro ⟨_, ⟨W, hW, W', h', rfl⟩, rfl⟩
      exact ⟨W, hW, _, by rw [whittakerModel_twist]; exact ⟨W', h', rfl⟩, (localZetaIntegral_detTwist 0 a W W').symm⟩
  · constructor
    · rintro ⟨W, hW, _, h', rfl⟩
      rw [whittakerModel_twist] at h'
      obtain ⟨W', h', rfl⟩ := h'
      exact ⟨_, ⟨W, hW, W', h', rfl⟩, by rw [tilde_detTwist, localZetaIntegral_detTwist]⟩
    · rintro ⟨_, ⟨W, hW, W', h', rfl⟩, rfl⟩
      exact ⟨W, hW, _, by rw [whittakerModel_twist]; exact ⟨W', h', rfl⟩, by rw [tilde_detTwist, localZetaIntegral_detTwist]⟩
  · rw [whittakerModel_twist] at hW''
    obtain ⟨W', h', rfl⟩ := hW''
    have q1 : Quot v P (PsiJ ψ 0 W W') (fun s => e (s + -a)) := by
      have := quot_sh (-a) q
      rw [sh_cancel] at this
      simpa only [localZetaIntegral_detTwist, neg_add_cancel_right] using this
    have q2 : Quot v Pd (PsiJ ψ (n - m - 1) (rt (partialLongWeylElement₂ n m v) (tilde W)) (tilde W')) (fun s => e' (s + -(-a))) := by
      have := quot_sh a q'
      have t : sh v a (sh v (-a) Pd) = Pd := by rw [sh_sh, add_neg_cancel, sh_zero]
      rw [t] at this
      simpa only [tilde_detTwist, localZetaIntegral_detTwist, add_neg_cancel_right, neg_neg] using this
    have := L.2.2 W hW W' h' _ _ q1 q2 (s + a)
    simp only [add_neg_cancel_right, neg_neg] at this
    rw [show 1 - (s + a) + a = 1 - s by ring] at this
    rw [sgn_tw, this]
end tw
section fin
open LocalCoefficientsStatement.LocalCoefficientFormulas Ld
variable {P : ℂ[X]}
theorem l1_eval {q : ℝ} {g : ℂ → ℂ} (h : LocalFactorsTheory.IsLaurentPolynomialInPower q g) (P : ℂ[X]) : LocalFactorsTheory.IsLaurentPolynomialInPower q fun s => P.eval (g s) := by
  simp only [Polynomial.eval_eq_sum_range]
  exact l1_sum _ fun i => l1_mul (l1_const _) (l1_pow h i)
theorem q1 : 1 < (qv v : ℝ) := by exact_mod_cast (SymplecticTransfer.one_lt_residueCard₇ v)
theorem l1_X : LocalFactorsTheory.IsLaurentPolynomialInPower (qv v) (fun s : ℂ => (qv v : ℂ) ^ (-s)) := by
  have := l1_mono (q := qv v) q1 (-1)
  simpa using this
theorem l1_X' : LocalFactorsTheory.IsLaurentPolynomialInPower (qv v) (fun s : ℂ => (qv v : ℂ) ^ (-(1 - s))) := by
  have : (fun s : ℂ => (qv v : ℂ) ^ (-(1 - s))) = fun s : ℂ => (qv v : ℂ) ^ (-1 : ℂ) * (qv v : ℂ) ^ s := funext fun s => by
    rw [← Complex.cpow_add _ _ q0]; congr 1; ring
  rw [this]
  exact l1_mul (l1_const _) laurent_ofReal_cpow
theorem exists_halfPlane_eval_ne_zero {Pd : ℂ[X]} (h : Pd.eval 0 = 1) : ∃ x₁ : ℝ, ∀ s : ℂ, x₁ < s.re → evq v Pd s ≠ 0 := by
  have c : ContinuousAt (fun X => Pd.eval X) 0 := Pd.continuous.continuousAt
  have e : ∀ᶠ X in 𝓝 (0 : ℂ), Pd.eval X ≠ 0 := c.eventually_ne (by rw [h]; exact one_ne_zero)
  obtain ⟨δ, hδ, k⟩ := Metric.eventually_nhds_iff.1 e
  have qp : 0 < qv v := SymplecticTransfer.residueCard_pos₃ v
  refine ⟨-Real.logb (qv v) δ, fun s hs => k ?_⟩
  rw [dist_zero_right, Complex.norm_cpow_eq_rpow_re_of_pos qp, ← Real.rpow_logb qp q1.ne' hδ]
  simp only [Complex.neg_re]
  exact Real.rpow_lt_rpow_of_exponent_lt q1 (by linarith)
theorem mono_l1 {η : ℂ → ℂ} (h : Ja.Mono v η) : LocalFactorsTheory.IsLaurentPolynomialInPower (qv v) fun s => η (1 - s) := by
  obtain ⟨c, f, -, e⟩ := h
  have : (fun s : ℂ => η (1 - s)) = fun s : ℂ => (c * (qv v : ℂ) ^ (-(f * 1 : ℂ))) * (qv v : ℂ) ^ ((f : ℂ) * s) := funext fun s => by
    rw [e, mul_assoc, ← Complex.cpow_add _ _ q0]; congr 2; ring
  rw [this]
  exact l1_mul (l1_const _) (l1_mono q1 f)
theorem core {P Pd Q1 Q2 D1 D2 : ℂ[X]} {ε η1 η2 Ψ e' : ℂ → ℂ} (hPd : Pd.eval 0 = 1)
    (G : ∀ s, ε s * evq v P s * (evq v D1 (1 - s) * evq v D2 (1 - s)) =
      ((η1 s * evq v Q1 s) * (η2 s * evq v Q2 s)) * evq v Pd (1 - s))
    (hq : Quot v Pd Ψ e') (he : ∀ s, e' (1 - s) = ε s * evq v P s) (m1 : Ja.Mono v η1) (m2 : Ja.Mono v η2) :
    ∃ e'', Quot v (D1 * D2) Ψ e'' ∧ ∀ s, e'' (1 - s) = (η1 s * η2 s) * (Q1 * Q2).eval (MirabolicRankinSelberg.Xs v s) := by
  refine ⟨fun s => (η1 (1 - s) * η2 (1 - s)) * (Q1 * Q2).eval ((qv v : ℂ) ^ (-(1 - s))), ⟨l1_mul (l1_mul (mono_l1 m1) (mono_l1 m2)) (l1_eval l1_X' _), ?_⟩,
    fun s => by simp [MirabolicRankinSelberg.Xs]⟩
  obtain ⟨x₀, k⟩ := hq.2
  obtain ⟨x₁, k'⟩ := exists_halfPlane_eval_ne_zero (v := v) hPd
  refine ⟨max x₀ x₁, fun s hs => ?_⟩
  have a := G (1 - s)
  have b := he (1 - s)
  simp only [sub_sub_cancel] at a b
  have c := k s (lt_of_le_of_lt (le_max_left _ _) hs)
  refine mul_right_cancel₀ (k' s (lt_of_le_of_lt (le_max_right _ _) hs)) ?_
  rw [c] at b
  simp only [evq, eval_mul] at a b ⊢
  linear_combination (-1 : ℂ) * a + (-(D1.eval ((qv v : ℂ) ^ (-s)) * D2.eval ((qv v : ℂ) ^ (-s)))) * b
theorem quot_one {e : ℂ → ℂ} (h : Quot v P (fun _ => 1) e) (s) : e s = evq v P s := by
  obtain ⟨a, x, k⟩ := h
  exact l1_ext q1 a (l1_eval l1_X _) (x := x) (fun s hs => by simpa [evq] using k s hs) s
end fin
end RankinSelbergTheory.LocalTestVectors
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
noncomputable section
namespace RankinSelbergTheory.LocalTestVectors
open SymplecticTransfer AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open Polynomial Ld
section gen
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : Pl K} {w : Pl L} {c : Fv K v ≃+* Fv L w}
  {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem eqv_of_rIso {χ : AddChar (Fv K v) Circle} {ρ ρ' : Rp (GLv (Fin n) v)} (h : IsIsomorphicRep ρ ρ') : Eqv χ ρ ρ' := by
  refine ⟨(whittakerModel_subset_of_iso₂ (Lc.RIso.symm h)).antisymm (whittakerModel_subset_of_iso₂ h), (whittakerModel_subset_of_iso₂ (Lc.RIso.symm h)).antisymm (whittakerModel_subset_of_iso₂ h), ?_⟩
  obtain ⟨e, he⟩ := h
  have : ∀ z : ℂ, ρ.π (GeneralLinearGroup.scalar _ (-1)) = z • 1 ↔ ρ'.π (GeneralLinearGroup.scalar _ (-1)) = z • 1 := fun z =>
    ⟨fun k => LinearMap.ext fun y => by
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [← he, k]; simp,
     fun k => LinearMap.ext fun y => e.injective (by rw [he, k]; simp)⟩
  simp only [centralCharacterNegOne, this]
theorem pull_ind (t : IsNormPreservingLocalIso c) (β : Blocks n) (π : ∀ i, Rp (GLv (β.B i) w)) :
    IsIsomorphicRep (pull c (parabolicProduct β π)) (parabolicProduct β fun i => pull c (π i)) := by
  have k : ∀ f ∈ ParabolicInducedSpace β (fun i => pull c (π i)) 0, f ∘ gm c.symm ∈ ParabolicInducedSpace β π 0 := fun f hf => by
    have := Lc.mem_I.1 (t.symm.ind hf)
    refine Lc.mem_I.2 ⟨this.1, fun l p g e => (this.2 l p g e).trans ?_⟩
    refine congrArg (fun A => (_ • PiTensorProduct.map A) _) (funext fun i => congrArg (π i).π (gm_gm _))
  refine ⟨{ toFun := fun f => ⟨f.1 ∘ gm c, t.ind f.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun f => ⟨f.1 ∘ gm c.symm, k f.1 f.2⟩
            left_inv := fun f => Subtype.ext (funext fun g => congrArg f.1 (gm_gm g))
            right_inv := fun f => Subtype.ext (funext fun g => congrArg f.1 (gm_gm (c := c.symm) g)) },
    fun g f => Subtype.ext (funext fun u => ?_)⟩
  show f.1 (gm c u * gm c g) = f.1 (gm c (u * g))
  rw [map_mul]
theorem fin_pull (ρ : Rp (GLv ι w)) : IsIsomorphicRep (reindexToFin (pull c ρ)) (pull c (reindexToFin ρ)) :=
  ⟨.refl _ _, fun g y => by
    show ρ.π _ y = ρ.π _ y
    congr 2⟩
end gen
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} {ψ : AddChar (Fv F v) Circle}
theorem gamma_factor_multiplicative {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} {ρ : Rp (GLv (Fin m) v)} {P Pd ε Q Qd η}
    (hn : 0 < n) (hm : 0 < m) (hc : Continuous ψ) (h1 : ψ ≠ 1) (hπ : ∀ i, (π i).Good ∧ Generic (reindexToFin (π i)) ψ)
    (g : ρ.Good) (w : Generic ρ ψ) (L : HasPairLAndEpsilonFactors ρ (parabolicProduct β π) ψ P Pd ε) (L' : ∀ i, HasPairLAndEpsilonFactors ρ (reindexToFin (π i)) ψ (Q i) (Qd i) (η i)) :
    GamMul v P Pd ε Q Qd η := by
  obtain ⟨x, c, t⟩ := ex_pt v
  have G : WeilDeligneTheory.GoodPsi x (pψ c ψ) := psi_pull t hc h1
  have A := (LocalHarmonicAnalysis.j31 x n m β (fun i => pull c (π i)) (pull c ρ) (pψ c ψ) P Pd ε Q Qd η hn hm G
    (fun i => ⟨t.good (hπ i).1, (gen_iso (Lc.RIso.symm (fin_pull (π i))) (gen_pull (hπ i).2))⟩) (t.good g) (gen_pull w)).2
    ((Eqv.le Eqv.rfl (eqv_of_rIso (Lc.RIso.symm (pull_ind t β π)))).1 (t.le L))
    (fun i => (Eqv.le Eqv.rfl (eqv_of_rIso (fin_pull (π i)))).1 (t.le (L' i)))
  simpa only [GamMul, evq, t.q] using A
end RankinSelbergTheory.LocalTestVectors
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
noncomputable section
namespace RankinSelbergTheory.LocalTestVectors
open SymplecticTransfer AutomorphicRepresentationsGL RankinSelbergTheory.GlobalIntegralRelations
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne)
open Polynomial Ld
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {ψ : AddChar (Fv K v) Circle}
theorem le_fin {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Rp (GLv (Fin n) v)} (h : Fintype.card ι = 1) (e : ι ≃ Fin 1)
    (σ : Rp (GLv (Fin 1) v)) {P Pd ε} (L : HasPairLAndEpsilonFactors ρ σ ψ P Pd ε) : HasPairLAndEpsilonFactors ρ (reindexToFin (reidx e σ)) ψ P Pd ε := by
  have key : ∀ (d : ℕ) (hd : d = 1) (f : Fin d ≃ ι), HasPairLAndEpsilonFactors ρ (reidx f (reidx e σ)) ψ P Pd ε := by
    rintro d rfl f
    have b : Eqv ψ (reidx f (reidx e σ)) σ := eqv_of_rIso ⟨LinearEquiv.refl ℂ σ.Y, fun g y => by
      show σ.π _ y = σ.π g y
      congr 2
      exact Units.ext (Matrix.ext fun a b => by
        show g.val (f.symm (e.symm a)) (f.symm (e.symm b)) = g.val a b
        rw [Subsingleton.elim (f.symm (e.symm a)) a, Subsingleton.elim (f.symm (e.symm b)) b])⟩
    exact (Eqv.le Eqv.rfl b).1 L
  exact key _ h _
end RankinSelbergTheory.LocalTestVectors
end
end

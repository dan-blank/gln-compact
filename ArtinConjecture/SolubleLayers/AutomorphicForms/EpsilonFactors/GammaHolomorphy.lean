import ArtinConjecture.GaloisFields.LFunctions.StripIdentity.LocalRatio
import ArtinConjecture.GaloisFields.LFunctions.GammaFactors.Holomorphy
import ArtinConjecture.GaloisFields.Statements.EpsilonFactors.Unramified
set_option maxHeartbeats 800000
noncomputable section
open NumberField MeasureTheory Complex
open scoped Classical
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.LocalValueStripIdentity

namespace ArtinSoluble.X.L7

def GammaHolomorphy.Unr (m : ℕ) : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x)
    (σ : LocalCorrespondence.Irr x m), σ.Generic → ∃ (c₀ : ℂ) (e f : ℤ), ∀ (N : ℕ) (τ : LocalCorrespondence.Irr x N) (ts : Multiset ℂ), m ≤ N →
    ts.card = N → (∀ t ∈ ts, t ≠ 0) → (rr x N τ).IsTemperedParameter → IsUnramifiedWithPowerSums τ (psum ts) →
    (∀ s, rankinSelbergEpsilon D τ σ s = c₀ ^ N * ts.prod ^ e * (x.q : ℂ) ^ (((N : ℤ) * f : ℤ) * s)) ∧
    (∀ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 → ∀ Vd : LocalCorrespondence.WD x m, (rr x m σ).IsDual Vd →
      ∀ s, rankinSelbergGamma D τ σ s = rankinSelbergEpsilon D τ σ s * frobeniusDetProduct (rr x m σ) Φ ts s / dualFrobeniusDetProduct Vd Φ ts s) ∧
    ∀ τ' : LocalCorrespondence.Irr x N, τ.IsDual τ' → IsUnramifiedWithPowerSums τ' (psum (ts.map (·⁻¹)))

theorem GammaHolomorphy.unr (hG : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor.GamUnr2) (hTG : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered.TemperedIsGeneric) {m} (pos : 0 < m) : GammaHolomorphy.Unr m := fun a ε rr L x D σ g =>
  let ⟨c, e, f, h⟩ := hG a ε rr L x D m σ g pos
  ⟨c, e, f, fun N τ ts le cd ne t => h N τ ts le (hTG a ε rr L x N τ (pos.trans_le le) t) cd ne t⟩

open ArtinGaloisProofs.GammaFactorHolomorphy₂

theorem GammaHolomorphy.pack {m : ℕ} {x : LocalCorrespondence.LF} {θ A : ℝ} (hθ : 0 < θ) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr)
    (hGU : GammaHolomorphy.Unr m) (D : LocalCorrespondence.Ms x) (σ : LocalCorrespondence.Irr x m) (hgen : σ.Generic) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1)
    (hN : ∃ d, Good A d (fun X => LocalCorrespondence.detOn (1 - X • (rr x m σ).ρ Φ) (rr x m σ).inertiaInvariantsKerMonodromy))
    (hD : ∀ Vd : LocalCorrespondence.WD x m, (rr x m σ).IsDual Vd → ∃ d, Good A d (fun X => LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy))
    (hA0 : 0 ≤ A) (hA : A ≤ (x.q : ℝ) ^ ((1 : ℝ) / 2 - θ)) (N : ℕ) (hmN : m ≤ N) :
    ∃ B : ℝ → ℝ, ∀ K, 0 ≤ K → ∀ (τ : LocalCorrespondence.Irr x N) (ts : Multiset ℂ), Multiset.card ts = N → (∀ t ∈ ts, ‖t‖ = 1) →
      (rr x N τ).IsTemperedParameter → ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums τ (psum ts) →
      DifferentiableOn ℂ (fun s => ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ (1 / 2 + s)) (strip K θ) ∧
      (∀ s ∈ strip K θ, ‖ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ (1 / 2 + s)‖ ≤ B K) ∧
      ∀ τ' : LocalCorrespondence.Irr x N, τ.IsDual τ' → ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums τ' (psum (ts.map (·⁻¹))) := by
  obtain ⟨c₀, e, f, hG⟩ := hGU a ε rr hL x D σ hgen
  obtain ⟨Vd, hVd⟩ := dual_ex (rr x m σ)
  obtain ⟨d₁, h₁⟩ := hN
  obtain ⟨d₂, h₂⟩ := hD Vd hVd
  refine ⟨fun K => gammaFactorBound x.q θ K c₀ N ((N : ℤ) * f) A d₁ d₂, fun K hK τ ts hc hts hT hU => ?_⟩
  have hnz := (norm_inv_eq_one_and_ne_zero_of_norm_eq_one ts hts).2.1
  obtain ⟨heps, hform, hdual⟩ := hG N τ ts hmN hc hnz hT hU
  have hfs := fac_strip (q_two x) hθ hK D σ (rr x m σ) Vd Φ c₀ e f h₁ h₂ hA0 hA τ ts hts hc
    (hform Φ hΦ Vd hVd) heps
  exact ⟨hfs.1, hfs.2, hdual⟩

theorem gamHol (hPG : ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData.ParGen) (hG : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor.GamUnr2) (hTG : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered.TemperedIsGeneric) (hRP : RootsPt) (hRB : RootBd) (hB41 : SatakeBoundAndDual) :
    ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.GamHolB T gc g R n O κ Tw S M r := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hBF g R
  refine ⟨R, fun n hn O => ⟨0, fun M₀ _ => ⟨0, fun κ _ Tw _ S M _ _ _ r hr => ?_⟩⟩⟩
  beta_reduce
  unfold ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.GamHolB
  intro W i μ _ f _ _ _ v c t _
  have hrR : r ≤ R := (Finset.mem_Icc.1 hr).2
  have hθ : 0 < th R := by unfold th; positivity
  have hrk : ∀ b, (base T).rank (c.2.1 b) ≤ R := fun b =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans (c.2.2.le.trans hrR)
  have hrk' : ∀ b, (base T).rank ((base T).star (c.2.1 b)) ≤ R := fun b =>
    ((hB41 k k' L K hS T gc hBF).2 (c.2.1 b)).2.1.le.trans (hrk b)
  have hB := hRB k k' L K hS T R
  refine ⟨fun h a ε rr hL S' hPt σ₁ σb σ₂ h1 h2 hTr ω E _ _ hDual hp => ?_,
    fun h a ε rr hL S' hPt σ' h1 ω E _ _ hp => ?_⟩
  · obtain ⟨Φ, hΦ⟩ := frob_ex hL.1 (g.Qs v h).D
    have hgen := hPG k k' L K hS T r c t S' hPt a ε rr hL (g.Qs v h).w
    have hR := hRP k k' L K hS T r c t S' hPt a ε rr hL (g.Qs v h).w
    have hN1 := hR.1 σ₁ h1 Φ hΦ
    have hN2 := hR.2 σb σ₂ h2 hTr Φ hΦ
    have hA0 : (0 : ℝ) ≤ RamanujanSelberg.q (g.Qs v h).w ^ ((1 : ℝ) / 2 - th R) := Real.rpow_nonneg (q_pos (g.Qs v h).w).le _
    have g1N := good_of_form hN1.1 (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (g.Qs v h).w) (t b)).2) (fun b α hα => hB _ (hrk b) (g.Qs v h).w α hα)
    have g1D : ∀ Vd, (rr (LocalCorrespondence.lf (g.Qs v h).w) r σ₁).IsDual Vd → ∃ d, Good (RamanujanSelberg.q (g.Qs v h).w ^ ((1 : ℝ) / 2 - th R)) d
        (fun X => LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy) := fun Vd hVd =>
      good_of_form (hN1.2 Vd hVd) (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (g.Qs v h).w) (t b)).1)
        (fun b α hα => (hB _ (hrk' b) (conjOf (g.Qs v h).w) α hα).trans_eq (by rw [q_conj]))
    have g2N := good_of_form hN2.1 (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (conjOf (g.Qs v h).w)) (t b)).2)
      (fun b α hα => (hB _ (hrk b) (conjOf (g.Qs v h).w) α hα).trans_eq (by rw [q_conj]))
    have g2D : ∀ Vd, (rr (LocalCorrespondence.lf (g.Qs v h).w) r σ₂).IsDual Vd → ∃ d, Good (RamanujanSelberg.q (g.Qs v h).w ^ ((1 : ℝ) / 2 - th R)) d
        (fun X => LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy) := fun Vd hVd =>
      good_of_form (hN2.2 Vd hVd) (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (conjOf (g.Qs v h).w)) (t b)).1)
        (fun b α hα => (hB _ (hrk' b) (conjOf (conjOf (g.Qs v h).w)) α hα).trans_eq (by rw [q_conj, q_conj]))
    obtain ⟨B₁, hB₁⟩ := GammaHolomorphy.pack hθ hL (GammaHolomorphy.unr hG hTG (Finset.mem_Icc.1 hr).1) (g.Qs v h).D σ₁ (hgen.1 σ₁ h1).1 Φ hΦ g1N g1D hA0 le_rfl
      (2 * n + 1) (by omega)
    obtain ⟨B₂, hB₂⟩ := GammaHolomorphy.pack hθ hL (GammaHolomorphy.unr hG hTG (Finset.mem_Icc.1 hr).1) (g.Qs v h).Dm σ₂ (hgen.2 σb σ₂ h2 hTr).1 Φ hΦ g2N g2D hA0 le_rfl
      (2 * n + 1) (by omega)
    obtain ⟨p, -, -, hpo⟩ := hp
    have := E.prob
    have hfm : AEStronglyMeasurable E.f E.μ := by
      have h0 := (E.integ 1 1).aestronglyMeasurable
      have e : (fun o => E.f o * E.W₁ o 1 * E.W₂ o 1) = E.f :=
        funext fun o => by rw [(E.one o).1, (E.one o).2, mul_one, mul_one]
      rwa [e] at h0
    obtain ⟨Cf, hCf⟩ := E.fb
    apply diffOn_half
    intro K hK
    have key : ∀ o, DifferentiableOn ℂ (fun s => ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
        ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) (strip K (th R)) ∧
        ∀ s ∈ strip K (th R), ‖ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
          ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)‖ ≤ B₁ K * B₂ K := by
      intro o
      obtain ⟨hc, hnm, hps⟩ := charpoly_roots_of_unitary _ (unit_smul (W.ζ i v) (p o).val)
      have hU := (hpo o).2
      rw [hps] at hU
      have F1 := hB₁ K hK (E.τ₁ o) _ hc hnm (E.temp a ε rr hL o).1 hU
      have F2 := hB₂ K hK (E.τ₂ o) _ (by rw [Multiset.card_map, hc]) (norm_inv_eq_one_and_ne_zero_of_norm_eq_one _ hnm).1 (E.temp a ε rr hL o).2
        (F1.2.2 (E.τ₂ o) (hDual o))
      refine ⟨F1.1.mul F2.1, fun s hs => ?_⟩
      rw [norm_mul]
      exact mul_le_mul (F1.2.1 s hs) (F2.2.1 s hs) (norm_nonneg _) ((norm_nonneg _).trans (F1.2.1 s hs))
    exact integral_strip E.μ E.f hfm Cf hCf _ (strip K (th R)) (isOpen_strip K (th R))
      (fun s _ => (E.gmeas r σ₁ σ₂ (1 / 2 + s)).aestronglyMeasurable) (B₁ K * B₂ K)
      (fun s hs o => (key o).2 s hs) (fun o => (key o).1)
  · obtain ⟨Φ, hΦ⟩ := frob_ex hL.1 (g.Qi v h).Dx
    have hgen := hPG k k' L K hS T r c t S' hPt a ε rr hL (g.Qi v h).w
    have hR := hRP k k' L K hS T r c t S' hPt a ε rr hL (g.Qi v h).w
    have hN1 := hR.1 σ' h1 Φ hΦ
    have hA0 : (0 : ℝ) ≤ RamanujanSelberg.q (g.Qi v h).w ^ ((1 : ℝ) / 2 - th R) := Real.rpow_nonneg (q_pos _).le _
    have g1N := good_of_form hN1.1 (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (g.Qi v h).w) (t b)).2)
      (fun b α hα => hB _ (hrk b) (g.Qi v h).w α hα)
    have g1D : ∀ Vd, (rr (LocalCorrespondence.lf (g.Qi v h).w) r σ').IsDual Vd → ∃ d, Good (RamanujanSelberg.q (g.Qi v h).w ^ ((1 : ℝ) / 2 - th R)) d
        (fun X => LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy) := fun Vd hVd =>
      good_of_form (hN1.2 Vd hVd) (fun b => (norm_cpow_mul_I_and_neg_eq_one (q_pos (g.Qi v h).w) (t b)).1)
        (fun b α hα => (hB _ (hrk' b) (conjOf (g.Qi v h).w) α hα).trans_eq (by rw [q_conj]))
    obtain ⟨B₁, hB₁⟩ := GammaHolomorphy.pack hθ hL (GammaHolomorphy.unr hG hTG (Finset.mem_Icc.1 hr).1) (g.Qi v h).Dx σ' (hgen.1 σ' h1).1 Φ hΦ g1N g1D hA0 le_rfl
      (2 * n + 1) (by omega)
    obtain ⟨p, -, -, hpo⟩ := hp
    have := E.prob
    obtain ⟨Cf, hCf⟩ := E.fmeas.2
    apply diffOn_half
    intro K hK
    have key : ∀ o, DifferentiableOn ℂ (fun s => ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s))
        (strip K (th R)) ∧
        ∀ s ∈ strip K (th R), ‖ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s)‖ ≤ B₁ K := by
      intro o
      obtain ⟨hc, hnm, hps⟩ := charpoly_roots_of_unitary _ (unit_one (p o).val)
      have hU := (hpo o).2
      rw [hps] at hU
      have F1 := hB₁ K hK (E.τ o) _ hc hnm (E.temp a ε rr hL o) hU
      exact ⟨F1.1, F1.2.1⟩
    exact integral_strip E.μ E.f E.fmeas.1.aestronglyMeasurable Cf hCf _ (strip K (th R)) (isOpen_strip K (th R))
      (fun s _ => (E.gmeas r σ' (1 / 2 + s)).aestronglyMeasurable) (B₁ K)
      (fun s hs o => (key o).2 s hs) (fun o => (key o).1)


end ArtinSoluble.X.L7

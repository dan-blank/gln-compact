import ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitSurjectivity
import ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitWeightDensity
import ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalVectors.SatakeBound
import ArtinConjecture.GaloisFields.TraceFormula.LocalWeights.UnramifiedSplitValue
import ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricExponents.Main
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Unramified.TemperedForms
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinSoluble.X.A12.Unr.CMFieldSatakeBound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity

theorem satBd (k : Type) [Field k] [NumberField k] [IsCMField k] (n : ℕ) (w : RamanujanSelberg.Pl k) (φ : RamanujanSelberg.G k n → ℂ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (v : σ.V) (hv : v ≠ 0)
    (hK : ∀ g ∈ RamanujanSelberg.KO (LocalCorrespondence.lf w).v n, σ.π g v = v) (loc : ArtinGalois.Aut.Loc w φ σ)
    (hφ : RamanujanSelberg.IsCuspForm φ) (l : (k →+* ℂ) → Multiset ℤ) (hl : ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ φ ((l τ).map fun m : ℤ => (m : ℂ))) :
    ∃ α, ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.HasLocalSatakeParameters σ v α ∧ ∀ a ∈ α, ‖a‖ ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)) := by
  obtain ⟨sph, T, T0, hT, cusp⟩ := loc
  refine (ArtinGaloisProofs.SatakeParameterBound.exists_satakeParameter_of_spherical σ v hv hK).imp fun α h => ⟨h, fun a m => ?_⟩
  have pos : 0 < n := (Multiset.card_pos_iff_exists_mem.2 ⟨a, m⟩).trans_eq h.1
  have cu := (cusp v fun z => hv (ArtinGaloisProofs.SatakeParameterBound.T_ker σ T T0 hT v z))
  have sat : RamanujanSelberg.Sat w (T v) α := by
    refine ⟨h.1, fun κ hκ g => by rw [← hT, h.2.1 κ hκ], fun ϖ hϖ i hi g => ?_⟩
    rw [ArtinGaloisProofs.SatakeParameterBound.hecke_T σ T hT, h.2.2 ϖ hϖ i hi, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  rw [norm_satakeParameter_eq_one ⟨n, pos, φ, hφ⟩ ⟨n, pos, _, cu.1⟩ (by filter_upwards [sph, cu.2] with u ⟨b, hb⟩ h using ⟨b, hb, h b hb⟩) l hl w α sat a m]
  refine Real.one_le_rpow (one_le_two.trans (ArtinGaloisProofs.SplitLocalValueScaling.q_ge_two w)) (sub_nonneg.2 (one_div_le_one_div_of_le two_pos ?_))
  have : (1 : ℝ) ≤ n := by exact_mod_cast pos
  nlinarith

def LocalValuePropertyCM (m : ℕ) (C : ℝ) : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [IsCMField k]
  [Algebra F k] (G : Glob F k) (Q : QS G) (t : Q.x.G (m + 1)), t.val.IsDiag →
  (∀ a b : Fin (m + 1), b.val = a.val + 1 →
    (∀ y : Q.x.K, ‖y‖ ≤ 1 → Q.D.ψ (t.val a a * (t.val b b)⁻¹ * y) = 1) ∧
    ∃ y : Q.x.K, ‖y‖ ≤ Q.x.q ∧ Q.D.ψ (t.val a a * (t.val b b)⁻¹ * y) ≠ 1) →
  ∃ a₀ κ : ℂ, κ ≠ 0 ∧ Q.SplitWhittakerOfTestFunction (splitCentreMaximalCompactIndicator Q t) 1 1 = κ ∧
    ∀ (c : ℂ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), c ≠ 0 →
      (∀ s, (Q.x.q : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 → Φ s = c * splitCentreMaximalCompactIndicator Q t s) →
    ∀ (φ : RamanujanSelberg.G k (m + 1) → ℂ) (σ₁ : LocalCorrespondence.Irr Q.x (m + 1)),
      RamanujanSelberg.IsCuspForm φ → (∃ l : (k →+* ℂ) → Multiset ℤ, ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ φ ((l τ).map fun m : ℤ => (m : ℂ))) →
      (∃ v : σ₁.V, v ≠ 0 ∧ ∀ g ∈ RamanujanSelberg.KO Q.x.v (m + 1), σ₁.π g v = v) → ArtinGalois.Aut.Loc Q.w φ σ₁ →
      (∃ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.IsDual σ₂) ∧ ∀ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.IsDual σ₂ →
        ∃ ρ : ℝ, C⁻¹ ≤ ρ ∧ ρ ≤ C ∧ Q.Bv Φ σ₁ σ₂ (c * a₀ * ρ) ∧ ∀ b : ℂ, Q.Bv Φ σ₁ σ₂ b → b = c * a₀ * ρ

def BvOut : Prop := ∀ m, ∃ C, 0 < C ∧ LocalValuePropertyCM m C

open ArtinGaloisProofs.SplitLocalValueScaling ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces in
theorem bvOut (h1 : KappaNe) (h2 : ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.DualEx) (h5 : HeckeUnitDistributionFormula) : BvOut := fun m => by
  obtain ⟨C, hC, hCb⟩ := ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces.rhoBd_holds (m + 1)
  refine ⟨C, hC, ?_⟩
  intro F k _ _ _ _ _ _ G Q t hd hc
  obtain ⟨A, hA⟩ := h5 m F k G Q t hd hc
  refine ⟨A, Q.SplitWhittakerOfTestFunction (ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator Q t) 1 1, h1 m F k G Q t hd hc, rfl, ?_⟩
  intro c Φ hc0 hΦ φ σ₁ hφ ⟨l, hl⟩ ⟨v, hv0, hvK⟩ hLoc
  refine ⟨h2 k (m + 1) Q.w φ σ₁ hLoc, ?_⟩
  intro σ₂ hdual
  obtain ⟨α, hαS, hαb⟩ := satBd k (m + 1) Q.w φ σ₁ v hv0 hvK hLoc hφ l hl
  obtain ⟨him, hlo, hhi⟩ := hCb (Q.x.q : ℝ) α (q_ge_two Q.w) hαS.1 hαb
  have hρ : rhoP (Q.x.q : ℝ) α = (((rhoP (Q.x.q : ℝ) α).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  obtain ⟨hB, hU⟩ := hA φ σ₁ σ₂ v α hv0 hLoc hdual hαS
  refine ⟨(rhoP (Q.x.q : ℝ) α).re, hlo, hhi, ?_, ?_⟩
  · rw [besselValue_iff_of_eq_mul_on_det_shell Q c hc0 Φ _ hΦ]
    have : c * A * (((rhoP (Q.x.q : ℝ) α).re : ℝ) : ℂ) / c = A * rhoP (Q.x.q : ℝ) α := by
      rw [← hρ]; field_simp
    rw [this]; exact hB
  · intro b hb
    have h := hU (b / c) ((besselValue_iff_of_eq_mul_on_det_shell Q c hc0 Φ _ hΦ σ₁ σ₂ b).1 hb)
    rw [← hρ, mul_assoc, ← h]; field_simp

end ArtinSoluble.X.A12.Unr.CMFieldSatakeBound

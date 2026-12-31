import ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalClassFieldTheory
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.depthResZ
open Matrix

theorem unif_exists (z : LocalCorrespondence.LF) : ∃ ϖ : z.Kˣ, RamanujanSelberg.Unif z.v ϖ := by
  obtain ⟨π, hπ⟩ := z.v.valuation_exists_uniformizer z.F
  have h1 : Valued.v ((π : z.F) : z.K) = WithZero.exp (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : z.F) : z.K) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.zero_ne_coe h1
  exact ⟨Units.mk0 _ h0, h1⟩

def KeyZ : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → LocalCorrespondence.All → ArtinGalois.LocalClassFieldConductor.ArtinReciprocityCommutesWithNorm →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x z : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x z)
  (n : ℕ), n.Prime → Odd n → ∃ C : ℕ, ∀ (y : LocalCorrespondence.LF) (jy : LocalCorrespondence.Ext x y) (χ : LocalCorrespondence.WD y 1) (ϖ : x.Kˣ) (e : ℕ)
  (V : LocalCorrespondence.WD x n), jy.deg = n → RamanujanSelberg.Unif x.v ϖ → (∃ ϖ' : y.Kˣ, (ϖ' : y.K) = jy.f ϖ ∧ RamanujanSelberg.Unif y.v ϖ') →
    LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => jy) (fun _ => χ) V →
    (∀ ϖ' : y.Kˣ, RamanujanSelberg.Unif y.v ϖ' →
      (∀ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' e (a y w : y.K) → LocalCorrespondence.LF.deg w = 0 → χ.ρ w = 1) ∧
      (∃ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' (e - 1) (a y w : y.K) ∧ LocalCorrespondence.LF.deg w = 0 ∧ χ.ρ w ≠ 1) ∧
      ∀ t : y.K ≃+* y.K, (∀ b, t (jy.f b) = jy.f b) → t ≠ RingEquiv.refl _ →
        ∃ w w' : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' (e - 1) (a y w : y.K) ∧ LocalCorrespondence.LF.deg w = 0 ∧ (a y w' : y.K) = t (a y w) ∧
          χ.ρ w ≠ χ.ρ w') →
    ∀ U : LocalCorrespondence.WD z n, ArtinGalois.SupportRestrictionCharacters.IsResS j V U → ∀ (χs : Fin n → (z.W →* ℂˣ)) (X : GL (Fin n) ℂ),
    (∀ w, U.ρ w * X.val = X.val * Matrix.diagonal fun b => ((χs b w : ℂˣ) : ℂ)) → ∀ b,
    ∀ ϖz : z.Kˣ, RamanujanSelberg.Unif z.v ϖz → C < e →
    ∃ h : z.W, LocalCorrespondence.LF.deg h = 0 ∧ ArtinGalois.EllipticPrimeRank.Congr z ϖz (e - C - 1) (a z h : z.K) ∧ ((χs b h : ℂˣ) : ℂ) ≠ 1

theorem of_key (hK : KeyZ) : ArtinGalois.LocalClassFieldConductor.DepthRestrictionOfReciprocity := by
  unfold KeyZ at hK
  intro hT _hC hA hN hCC
  unfold ArtinGalois.UniformDepthTransfer.DepthResZ
  intro a ε r hL x z j n hn ho
  obtain ⟨C, hC⟩ := hK hT hA hN a ε r hL x z j n hn ho
  refine ⟨C, ?_⟩
  intro y jy χ ϖ e V hdeg hϖ hϖ' hInd hχ U hU χs X hX b
  obtain ⟨ϖz, hϖz⟩ := unif_exists z
  have wit : C < e → ∃ h : z.W, LocalCorrespondence.LF.deg h = 0 ∧ ArtinGalois.EllipticPrimeRank.Congr z ϖz (e - C - 1) (a z h : z.K) ∧
      ((χs b h : ℂˣ) : ℂ) ≠ 1 := by
    intro hCe
    exact hC y jy χ ϖ e V hdeg hϖ hϖ' hInd hχ U hU χs X hX b ϖz hϖz hCe
  refine ⟨fun hCe => ?_, fun ψ hψ => ?_⟩
  · obtain ⟨h, h0, _, h1⟩ := wit hCe
    exact ⟨h, h0, h1⟩
  · by_cases hCe : C < e
    · by_contra hlt
      have hle : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ψ ≤ e - C - 1 := by omega
      obtain ⟨h, h0, hc, h1⟩ := wit hCe
      have := (hCC a ε r hL z ψ ϖz hϖz (e - C - 1)).1 hle h h0 hc
      rw [hψ h] at this
      have h2 := congrFun (congrFun this 0) 0
      simp at h2
      exact h1 (by rw [h2]; rfl)
    · omega

end ArtinGaloisProofs.depthResZ

import ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.CharacterTwist
import ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.WeilDeligneBasics
import ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilGroupInclusion
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertiaInvariantVector
open LocalCorrespondence (WD)
open LocalCorrespondence.LF (deg)
open ArtinGaloisProofs.e_r1 (tw1)
open ArtinGaloisProofs.e_comp (iso_symm iso_trans)
variable {x : LocalCorrespondence.LF} {n m l k : ℕ}

theorem inv_eq_bot_of_inverse_lFactor_eq_one {V : WD x n} {Φ : x.W} (h : ∀ s, V.WeilDeligneLFactorInv Φ s = 1) : V.inv = ⊥ := by
  have hq1 : (1 : ℝ) < x.q := by
    show (1 : ℝ) < (Ideal.absNorm x.v.asIdeal : ℕ)
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm x.v
  have hq : (x.q : ℂ) ≠ 0 := by
    intro h0; rw [Nat.cast_eq_zero] at h0; rw [h0] at hq1; norm_num at hq1
  have hnr : ∀ w : x.W, LocalCorrespondence.LF.nrm 1 w ≠ 0 := fun w h0 => hq (by simpa using (Complex.cpow_eq_zero_iff _ _).1 h0 |>.1)
  have hdeg : ∀ a b : x.W, deg (a * b) = deg a + deg b := fun a b => by simp [deg]
  have hdi : ∀ a : x.W, deg a⁻¹ = - deg a := fun a => by simp [deg]
  have hmem := ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.mem_inv' V
  have hsW : ∀ g, ∀ v ∈ V.inv, V.ρ g *ᵥ v ∈ V.inv := fun g v hv => (hmem _).2 fun w hw => by
    have h2 := (hmem v).1 hv (g⁻¹ * w * g) (by rw [hdeg, hdeg, hdi, hw]; ring)
    calc V.ρ w *ᵥ (V.ρ g *ᵥ v) = V.ρ (g * (g⁻¹ * w * g)) *ᵥ v := by
          rw [Matrix.mulVec_mulVec, ← map_mul]; congr 2; group
      _ = V.ρ g *ᵥ v := by rw [map_mul, ← Matrix.mulVec_mulVec, h2]
  have hsN : ∀ v ∈ V.inv, V.N *ᵥ v ∈ V.inv := fun v hv => (hmem _).2 fun w hw => by
    rw [Matrix.mulVec_mulVec, V.rel w, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, (hmem v).1 hv w hw]
    simp [LocalCorrespondence.LF.nrm, hw]
  by_contra hbot
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hbot
  obtain ⟨p, hp⟩ := V.nil
  have hpow : ∀ i, (V.N ^ i) *ᵥ v ∈ V.inv := fun i => by
    induction i with
    | zero => simpa using hv
    | succ i ih => rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hsN _ ih
  have hex : ∃ i, (V.N ^ i) *ᵥ v = 0 := ⟨p, by rw [hp, Matrix.zero_mulVec]⟩
  have hne : V.inertiaInvariantsKerMonodromy ≠ ⊥ := by
    have h0 : Nat.find hex ≠ 0 := fun h0 => hv0 (by simpa [h0] using Nat.find_spec hex)
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
    refine (Submodule.ne_bot_iff _).2 ⟨(V.N ^ i) *ᵥ v, ⟨hpow i, ?_⟩, Nat.find_min hex (by omega)⟩
    have := Nat.find_spec hex
    rw [hi, pow_succ', ← Matrix.mulVec_mulVec] at this
    exact this
  have hst : ∀ u ∈ V.inertiaInvariantsKerMonodromy, (V.ρ Φ).mulVecLin u ∈ V.inertiaInvariantsKerMonodromy := fun u hu => by
    refine ⟨hsW Φ u hu.1, ?_⟩
    have h2 : V.N *ᵥ u = 0 := hu.2
    have h3 := congrArg (fun A => A *ᵥ u) (V.rel Φ)
    simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero] at h3
    show V.N *ᵥ (V.ρ Φ *ᵥ u) = 0
    exact (smul_eq_zero.1 h3.symm).resolve_left (hnr Φ)
  let A : Module.End ℂ V.inertiaInvariantsKerMonodromy := (V.ρ Φ).mulVecLin.restrict hst
  have : Nontrivial V.inertiaInvariantsKerMonodromy := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue A
  obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
  have hμu : V.ρ Φ *ᵥ (u : Fin n → ℂ) = μ • (u : Fin n → ℂ) := congrArg Subtype.val hu.apply_eq_smul
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hμu
    have := congrArg (fun y => V.ρ Φ⁻¹ *ᵥ y) hμu
    simp only [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact hu.2 (Subtype.ext this)
  have hlog : Complex.log (x.q : ℂ) ≠ 0 := by
    rw [show (x.q : ℂ) = ((x.q : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log (by linarith)]
    exact Complex.ofReal_ne_zero.2 (Real.log_pos hq1).ne'
  let s : ℂ := Complex.log μ / Complex.log (x.q : ℂ)
  have hz : (x.q : ℂ) ^ (-s) * μ = 1 := by
    rw [Complex.cpow_def_of_ne_zero hq, show Complex.log (x.q : ℂ) * -s = -Complex.log μ by simp only [s]; field_simp,
      Complex.exp_neg, Complex.exp_log hμ0, inv_mul_cancel₀ hμ0]
  have hst' : ∀ u ∈ V.inertiaInvariantsKerMonodromy, (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin u ∈ V.inertiaInvariantsKerMonodromy := fun u hu => by
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact sub_mem hu (Submodule.smul_mem _ _ (hst u hu))
  have h1 := h s
  unfold LocalCorrespondence.WD.WeilDeligneLFactorInv LocalCorrespondence.detOn at h1
  rw [dif_pos hst'] at h1
  have hker : ((1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin.restrict hst') u = 0 := by
    apply Subtype.ext
    show (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ) *ᵥ (u : Fin n → ℂ) = 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hμu, smul_smul, hz, one_smul, sub_self]
  have hbo : LinearMap.ker ((1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin.restrict hst') ≠ ⊥ :=
    (Submodule.ne_bot_iff _).2 ⟨u, LinearMap.mem_ker.2 hker, hu.2⟩
  exact one_ne_zero (h1 ▸ LinearMap.det_eq_zero_iff_ker_ne_bot.2 hbo)

end ArtinGaloisProofs.InertiaInvariantVector

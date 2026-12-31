import ArtinConjecture.GaloisFields.LocalFields.InducedConductors.EpsilonOfSums
set_option autoImplicit false
open scoped Classical
open Matrix Complex
noncomputable section
namespace ArtinGaloisProofs.ConductorExponentInduction
open LocalCorrespondence LocalCorrespondence.LF
open LocalCorrespondence.LocalFieldBasicFacts (twistWeilDeligne₂)

variable {x y : LocalCorrespondence.LF} {n m : ℕ} {a : ArtinMapFamily} {ε : EpsilonFactorFunction}

theorem inv_stable (V : WD x n) (Φ : x.W) : ∀ u ∈ V.inv, V.ρ Φ *ᵥ u ∈ V.inv := by
  intro u hu
  simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at hu ⊢
  intro w hw
  have hd : deg (Φ⁻¹ * w * Φ) = 0 := by
    rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_inv, hw]; ring
  rw [Matrix.mulVec_mulVec, ← map_mul, show w * Φ = Φ * (Φ⁻¹ * w * Φ) by group, map_mul, ← Matrix.mulVec_mulVec,
    hu _ hd]

theorem invN_stable (V : WD x n) (Φ : x.W) : ∀ u ∈ V.inertiaInvariantsKerMonodromy, V.ρ Φ *ᵥ u ∈ V.inertiaInvariantsKerMonodromy := by
  intro u hu
  refine ⟨inv_stable V Φ u hu.1, ?_⟩
  have h0 : V.N *ᵥ u = 0 := hu.2
  have h := congrArg (· *ᵥ u) (V.rel Φ)
  simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero] at h
  show V.N *ᵥ (V.ρ Φ *ᵥ u) = 0
  exact (smul_eq_zero.1 h.symm).resolve_left (LocalCorrespondence.LocalFieldBasicFacts.nrm_ne 1 Φ)

theorem expo_detOn_finrank_mul_lq (V : WD x n) (Φ : x.W) (S : Submodule ℂ (Fin n → ℂ)) (hS : ∀ u ∈ S, V.ρ Φ *ᵥ u ∈ S) :
    IsExponentialMonomial (fun s => detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) S) (Module.finrank ℂ S * lq x) := by
  have hA : ∀ u ∈ S, (V.ρ Φ).mulVecLin u ∈ S := hS
  refine ⟨(-1) ^ Module.finrank ℂ S * LinearMap.det ((V.ρ Φ).mulVecLin.restrict hA), ?_, fun s => ?_⟩
  · refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (((LinearMap.isUnit_iff_ker_eq_bot _).2 ?_).map (LinearMap.det (M := S) (A := ℂ))).ne_zero
    refine (Submodule.eq_bot_iff _).2 fun u hu => Subtype.ext ?_
    have h0 : V.ρ Φ *ᵥ (u : Fin n → ℂ) = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hu)
    have h1 : V.ρ Φ⁻¹ *ᵥ (V.ρ Φ *ᵥ (u : Fin n → ℂ)) = u := by
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at h1
    exact h1.symm
  · have hc : ∀ u ∈ S, (-(x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin u ∈ S := fun u hu => by
      rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec]; exact S.smul_mem _ (hS u hu)
    have hr : (-(x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin.restrict hc =
        (-(x.q : ℂ) ^ (-s)) • (V.ρ Φ).mulVecLin.restrict hA :=
      LinearMap.ext fun u => Subtype.ext (by simp [Matrix.smul_mulVec])
    show detOn _ S = _
    rw [detOn, dif_pos hc, hr, LinearMap.det_smul, neg_pow, q_cpow, ← Complex.exp_nat_mul,
      show (Module.finrank ℂ S : ℂ) * ((lq x : ℂ) * -s) = -(((Module.finrank ℂ S * lq x : ℝ) : ℂ) * s) by
        push_cast; ring]
    ring

theorem expo_div_sub {G H : ℂ → ℂ} {g h : ℝ} (hG : IsExponentialMonomial G g) (hH : IsExponentialMonomial H h) : IsExponentialMonomial (fun s => G s / H s) (g - h) := by
  obtain ⟨b, hb, e⟩ := hG
  obtain ⟨b', hb', e'⟩ := hH
  refine ⟨b / b', div_ne_zero hb hb', fun s => ?_⟩
  show G s / H s = _
  rw [e, e', mul_div_mul_comm, ← Complex.exp_sub]
  congr 2
  push_cast; ring

theorem epsilon_exponent_induced (hE : IsEps a ε) (e : Ext x y) {σ : ℝ}
    (hσ : ∀ w' w, e.Im w' w → ∀ s : ℂ, nrm s w = nrm ((σ : ℂ) * s) w') (D : Ms x) (D' : Ms y)
    (hD : ∀ b, D'.ψ b = D.ψ (e.tr b)) {V : WD y m} {U : WD x n}
    (h : WD.IsInd (fun _ : Unit => e) (fun _ => V) U) {g : ℝ} (hg : IsExponentialMonomial (fun z => ε y D'.ψ (V.tr * nrm z)) g) :
    IsExponentialMonomial (fun s => ε x D.ψ (U.tr * nrm s)) (σ * g) := by
  obtain ⟨b, hb, hbe⟩ := hg
  refine ⟨ε x D.ψ U.tr / ε y D'.ψ V.tr * b, mul_ne_zero (div_ne_zero (hE.ne x D n U) (hE.ne y D' m V)) hb, fun s => ?_⟩
  have h1 := hE.ind x y e D D' m n V (twistWeilDeligne₂ V ((σ : ℂ) * s)) U (twistWeilDeligne₂ U s) hD h (ind_tw e hσ h s)
  rw [LocalCorrespondence.LocalFieldBasicFacts.tr_tw, LocalCorrespondence.LocalFieldBasicFacts.tr_tw, show ε y D'.ψ (V.tr * nrm ((σ : ℂ) * s)) = _ from hbe _] at h1
  have hv := hE.ne y D' m V
  show ε x D.ψ (U.tr * nrm s) = _
  rw [show (((σ * g : ℝ) : ℂ)) * s = (g : ℂ) * ((σ : ℂ) * s) by push_cast; ring]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hv, ← h1]
  ring

end ArtinGaloisProofs.ConductorExponentInduction

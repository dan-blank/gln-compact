import ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.ElementarySymmetricInverse
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

section nrm
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r)

theorem eLpNorm_comp_mul_right_of_invariant [Z.μ.IsMulRightInvariant] {f : RamanujanSelberg.G k r → ℂ} (hi : ∀ (a : RationalGeneralLinear k r) g, f (a.1 * g) = f g)
    (h : RamanujanSelberg.G k r) : eLpNorm (fun y => f (y * h)) 2 (Z.μ.restrict Z.D) = eLpNorm f 2 (Z.μ.restrict Z.D) := by
  have := Z.h
  have : SMulInvariantMeasure (RationalGeneralLinear k r) (RamanujanSelberg.G k r) Z.μ := ⟨fun c s _ => measure_preimage_mul Z.μ (c : RamanujanSelberg.G k r) s⟩
  have hfd : IsFundamentalDomain (RationalGeneralLinear k r) ((fun y => y * h) ⁻¹' Z.D) Z.μ :=
    Z.fd.preimage_of_equiv (measurePreserving_mul_right Z.μ h).quasiMeasurePreserving
      Function.bijective_id fun a x => mul_assoc (a : RamanujanSelberg.G k r) x h
  have hm : AEStronglyMeasurable (fun y => f (y * h)) (Z.μ.restrict Z.D) ↔
      AEStronglyMeasurable f (Z.μ.restrict Z.D) :=
    (Z.fd.aestronglyMeasurable_on_iff hfd (f := fun y => f (y * h))
      fun a x => (congrArg f (mul_assoc (a : RamanujanSelberg.G k r) x h)).trans (hi a (x * h))).trans
      (((measurePreserving_mul_right Z.μ h).restrict_preimage_emb
        (MeasurableEquiv.mulRight h).measurableEmbedding Z.D).aestronglyMeasurable_comp_iff
        (MeasurableEquiv.mulRight h).measurableEmbedding (g := f))
  by_cases h0 : AEStronglyMeasurable f (Z.μ.restrict Z.D)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable h0, eLpNorm_of_not_aestronglyMeasurable (mt hm.1 h0)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (hm.2 h0),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) h0,
    lintegral_fundamentalDomain_mul_right Z (f := fun y => ‖f y‖ₑ ^ (2 : ℝ≥0∞).toReal) (fun a g => by simp only [hi]) h]

theorem eLpNorm_hecke_le_card_mul [Z.μ.IsMulRightInvariant] {Sg : Finset (RamanujanSelberg.Pl k)} {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg)
    (g : GL (Fin r) (v.adicCompletion k)) {J : Finset (GL (Fin r) (v.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g J) {f : RamanujanSelberg.G k r → ℂ} (hf : Z.L2 Sg f) :
    eLpNorm (RamanujanSelberg.hecke v g f) 2 (Z.μ.restrict Z.D) ≤ J.card * eLpNorm f 2 (Z.μ.restrict Z.D) := by
  have e : RamanujanSelberg.hecke v g f = ∑ c ∈ J, fun x => f (x * RamanujanSelberg.finitePlaceEmbedding v c) := by
    funext x
    rw [ArtinGaloisProofs.a12_satake.hecke_J (hf.2.2.1 v hv) (one_mem _) (one_mem _) (show g = 1 * g * 1 by group) hJ x,
      Finset.sum_apply]
  rw [e]
  refine (CompatibilityTheory.MeasureTheory.eLpNorm_sum_le (fun c _ => (hf.1.comp (continuous_mul_const _)).aestronglyMeasurable) (by norm_num)).trans ?_
  simp only [Function.comp_def]
  rw [Finset.sum_congr rfl fun c _ => eLpNorm_comp_mul_right_of_invariant Z hf.2.1 _, Finset.sum_const, nsmul_eq_mul]

end nrm

end ArtinGaloisProofs.HeckeSpectralMeasurePair

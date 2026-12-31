import ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.WeilGroupCharacters
import ArtinConjecture.GaloisFields.Statements.ThetaSystems.EllipticParameterShape
import ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.InducingCharacterConductor
import ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.UnramifiedInduction
import ArtinConjecture.GaloisFields.LocalFields.WeilGroupCharacters.NormTwist
import ArtinConjecture.GaloisFields.LocalFields.WeilGroupCharacters.InducedTrivialCharacter
import ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.TraceCharacter
import ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.UnramifiedAdditiveCharacter
import ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilCharacterEigenvector
import ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.EllipticSupercuspidal
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.WeilGroupCharacters

theorem unr_q {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hLLC : LocalCorrespondence.LLC) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x y : LocalCorrespondence.LF}
    (j : LocalCorrespondence.Ext x y) {n : ℕ} (hd : j.deg = n) {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {ϖ' : y.Kˣ}
    (he : (ϖ' : y.K) = j.f ϖ) (hϖ' : RamanujanSelberg.Unif y.v ϖ') : y.q = x.q ^ n := by
  obtain ⟨f, hq, him⟩ := ArtinGaloisProofs.LocalParameterResInd.im_ex j
  have hnat := (hLLC.2.2.2.2.2.2 a ε r hL).2 x y j
  obtain ⟨w', hw'⟩ := (hL.1 y).1 ϖ'
  have hy1 : (1 : ℝ) < y.q := by exact_mod_cast ArtinGaloisProofs.a5e_cond.one_lt_q y
  have hx1 : (1 : ℝ) < x.q := by exact_mod_cast ArtinGaloisProofs.a5e_cond.one_lt_q x
  have hdw' : LocalCorrespondence.LF.deg w' = -1 := by
    have h1 := (hL.1 y).2.1 w'
    rw [hw', ArtinGaloisProofs.l4.norm_unif ϖ' hϖ'] at h1
    exact (zpow_right_injective₀ (by linarith) hy1.ne' h1).symm
  obtain ⟨w, hIm, hdw⟩ := him w'
  have h2 := hnat.1 w' w hIm
  have h3 : j.nm (j.f (ϖ : x.K)) = (ϖ : x.K) ^ j.deg := by
    unfold LocalCorrespondence.Ext.nm LocalCorrespondence.Ext.deg
    letI := j.f.toAlgebra
    exact Algebra.norm_algebraMap (ϖ : x.K)
  have h4 := (hL.1 x).2.1 w
  rw [h2, hw', he, h3, norm_pow, ArtinGaloisProofs.l4.norm_unif ϖ hϖ, hdw, hdw', hd, ← zpow_natCast, ← zpow_mul] at h4
  have h5 := zpow_right_injective₀ (by linarith) hx1.ne' h4
  rw [hq]
  congr 1
  omega

end ArtinGaloisProofs.WeilGroupCharacters

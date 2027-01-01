import Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.Statement
import Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.QuadraticCharacterSign
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
section
open NumberField Filter Complex Topology
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.ArchimedeanFunctionalEquation
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct

theorem ev_ne {h : ℂ → ℂ} (hd : Differentiable ℂ h) (h0 : h ≠ 0) (z : ℂ) : ∀ᶠ s in 𝓝[≠] z, h s ≠ 0 := by
  have an : AnalyticOnNhd ℂ h Set.univ := fun x _ => hd.analyticAt x
  rcases (an z (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with e | e
  · exact absurd (an.eq_of_eventuallyEq (g := 0) (fun x _ => analyticAt_const) e) h0
  · exact e

theorem eq0 {F : ℂ → ℂ} {z : ℂ} (hF : ContinuousAt F z) (H : ∀ᶠ s in 𝓝[≠] z, F s = 0) : F z = 0 :=
  tendsto_nhds_unique (hF.tendsto.mono_left nhdsWithin_le_nhds)
    ((tendsto_const_nhds (x := (0 : ℂ))).congr' (H.mono fun _ e => e.symm))

theorem continuous_invGammaComplex (l : ℤ) : Continuous (RankinSelbergTheory.iC l) := by
  unfold RankinSelbergTheory.iC
  exact (differentiable_Gammaℂ_inv.comp (differentiable_id.add_const _)).continuous

theorem invGammaComplex_ne_zero (l : ℤ) {s : ℂ} (h : 0 < s.re) : RankinSelbergTheory.iC l s ≠ 0 := by
  unfold RankinSelbergTheory.iC
  have : ((l.natAbs : ℂ) / 2).re = (l.natAbs : ℝ) / 2 := by simp
  have hp : 0 < (s + (l.natAbs : ℂ) / 2).re := by rw [add_re, this]; positivity
  refine inv_ne_zero ?_
  rw [Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by
    rw [cpow_def_of_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))]; exact exp_ne_zero _)) (Complex.Gamma_ne_zero_of_re_pos hp)

theorem continuousAt_complexGammaFactor₄ (l : ℤ) (r : ℝ) {z : ℂ} (h : z.re < 1) : ContinuousAt (gC l (r * I)) z := by
  unfold gC
  refine ContinuousAt.div ?_ ?_ (invGammaComplex_ne_zero l (by simp; linarith))
  · exact continuousAt_const.mul ((continuous_invGammaComplex l).continuousAt.comp (by fun_prop))
  · exact (continuous_invGammaComplex l).continuousAt.comp (by fun_prop)

end BaseChangeAndInduction.ArchimedeanFunctionalEquation
end
end
section
open NumberField Filter Complex Topology
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.ArchimedeanFunctionalEquation
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
variable [Fact AutomorphicRepresentationsGL.CharCusp]

theorem heckeCharCompNorm_cyclicChar_pow (C : CycExt k k' d s σ η) (j : ℕ) : LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (η.pow j) = Hecke.one k' := by
  obtain ⟨χ, hχ, ha⟩ := C.eta
  have hc : Continuous χ := cont_fin (N := k') inferInstance fun g hg => (hχ g).2 hg
  have hc' : Continuous (χ.comp (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti C.le))) :=
    hc.comp (continuous_inclusion (CharactersWithLocalConditions.Gal_anti C.le))
  have a' := AutomorphicTensorProduct.isArt_res C.le hc ha
  have h1 : ∀ x, (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le η).χ x = 1 := fun x => by
    have := IsArt.pow hc' a' 1 (fun g => by
      rw [pow_one]; exact (hχ _).2 g.2) x
    simpa using this
  refine Hecke.ext' fun x => ?_
  have e : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (η.pow j)).χ x = (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le η).χ x ^ (j : ℤ) := rfl
  rw [e, h1]
  simp [Hecke.one]
end BaseChangeAndInduction.ArchimedeanFunctionalEquation
end
end

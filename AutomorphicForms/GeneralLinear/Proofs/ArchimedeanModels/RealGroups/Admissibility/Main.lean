import AutomorphicForms.GeneralLinear.ArchimedeanModels.InvariantBumps
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.Measurability
import AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.IntegralClopen
import AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealGroupAdmissibility
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open Polynomial

variable {n : ℕ}

theorem cont_emb {R S : Type} [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalRing R] [IsTopologicalRing S]
    (φ : R →ₙ+* S) (h : Continuous φ) : Continuous (emb φ : GL (Fin n) R → GL (Fin n) S) := by
  unfold emb
  refine Continuous.units_map _ ?_
  show Continuous fun g : Matrix (Fin n) (Fin n) R => (1 + (g - 1).map φ : Matrix (Fin n) (Fin n) S)
  exact continuous_const.add ((continuous_id.sub continuous_const).matrix_map h)

theorem continuous_archEmbedding {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : Continuous (jA A i : GL (Fin n) 𝕜 → G k n) := by
  have h : Continuous (fun x : 𝕜 => (Pi.single i x : ι → 𝕜)) := by
    refine continuous_pi fun l => ?_
    by_cases h : l = i
    · subst h; simp only [Pi.single_eq_same]; exact continuous_id
    · simpa [Pi.single_apply, h] using continuous_const
  exact (cont_emb infiniteInclusion GeneralLinearForms.Proofs₂.AdeleNormBasics.continuous_einf).comp (cont_emb (A.s i) (A.conti.comp h))

theorem sd_vol : IsSelfDualMeasure (volume : Measure ℝ) := by
  refine ⟨inferInstance, ?_⟩
  have : dd ℝ = 1 := by simp [dd]
  simp only [this, Nat.cast_one, mul_one, Real.norm_eq_abs, sq_abs]
  have h := integral_gaussian Real.pi
  rw [div_self Real.pi_ne_zero, Real.sqrt_one] at h
  exact h

end GeneralLinearForms.Proofs₂.RealGroupAdmissibility

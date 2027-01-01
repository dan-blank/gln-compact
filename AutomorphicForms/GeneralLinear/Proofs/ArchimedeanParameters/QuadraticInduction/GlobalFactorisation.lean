import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.GammaDuplication
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticInduction.TwistInvariance
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.ParameterGodementJacquet GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter

theorem ER_map_add (𝕜 : Type) [RCLike 𝕜] (L : Multiset CharacterEntry) (x s : ℂ) : GaussianGammaProductRight 𝕜 (L.map (· + (0, x))) s = GaussianGammaProductRight 𝕜 L (s + x) := by
  simp only [GaussianGammaProductRight, Multiset.map_map, Function.comp, Prod.fst_add, Prod.snd_add, add_zero]
  congr 2; funext y; rw [show s + (y.2 + x) = s + x + y.2 by ring]
theorem EL_map_add (𝕜 : Type) [RCLike 𝕜] (L : Multiset CharacterEntry) (x s : ℂ) : GaussianGammaProductLeft 𝕜 (L.map (· + (0, x))) s = GaussianGammaProductLeft 𝕜 L (s + x) := by
  simp only [GaussianGammaProductLeft, Multiset.map_map, Function.comp, Prod.fst_add, Prod.snd_add, add_zero]
  congr 2; funext y; rw [show s + (y.2 + x) = s + x + y.2 by ring]

def ShiftedParameterMultiset {ι : Type} [Fintype ι] {r : ℕ} (x : Fin r → ℝ) (L : Fin r → ι → List CharacterEntry) : Multiset CharacterEntry :=
  ∑ τ, ∑ j, (L j τ : Multiset CharacterEntry).map (· + (0, (x j : ℂ)))

theorem multiset_map_finset_sum₂₇ {α β ι : Type} (f : α → β) (t : Finset ι) (g : ι → Multiset α) : (∑ i ∈ t, g i).map f = ∑ i ∈ t, (g i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) _ _

section
variable {ι : Type} [Fintype ι] {r : ℕ} (x : Fin r → ℝ) (L : Fin r → ι → List CharacterEntry)

theorem map_snd_shiftedParams : (ShiftedParameterMultiset x L).map Prod.snd = ∑ τ, ∑ j, (L j τ : Multiset CharacterEntry).map (fun y => y.2 + (x j : ℂ)) := by
  simp only [ShiftedParameterMultiset, multiset_map_finset_sum₂₇, Multiset.map_map, Function.comp, Prod.snd_add]

theorem ER_RR_eq_prod (s : ℂ) : GaussianGammaProductRight ℝ (ShiftedParameterMultiset x L) s = ∏ j, ∏ τ, GaussianGammaProductRight ℝ (L j τ) (s + x j) := by
  simp only [ShiftedParameterMultiset, ER_sum_eq_prod₃, ER_map_add]; exact Finset.prod_comm
theorem EL_RR_eq_prod (s : ℂ) : GaussianGammaProductLeft ℝ (ShiftedParameterMultiset x L) s = ∏ j, ∏ τ, GaussianGammaProductLeft ℝ (L j τ) (s + x j) := by
  simp only [ShiftedParameterMultiset, EL_sum_eq_prod₂, EL_map_add]; exact Finset.prod_comm

theorem comb (H H' : Fin r → ℂ → ℂ) (c b : Fin r → ℂ) (hc : ∀ i, c i ≠ 0)
    (fe : ∀ i s, H i s * ∏ τ, GaussianGammaProductRight ℝ (L i τ) s = c i * exp (b i * s) * H' i (1 - s) * ∏ τ, GaussianGammaProductLeft ℝ (L i τ) s) :
    ∃ C B : ℂ, C ≠ 0 ∧ ∀ s, (∏ i, H i (s + x i)) * GaussianGammaProductRight ℝ (ShiftedParameterMultiset x L) s = C * exp (B * s) * (∏ i, H' i ((1 - s) + ((-x i : ℝ) : ℂ))) * GaussianGammaProductLeft ℝ (ShiftedParameterMultiset x L) s := by
  refine ⟨∏ i, c i * exp (b i * x i), ∑ i, b i, Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (hc i) (exp_ne_zero _), fun s => ?_⟩
  rw [ER_RR_eq_prod, EL_RR_eq_prod, Finset.sum_mul, exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fe i, mul_add, exp_add, show (1 : ℂ) - (s + x i) = 1 - s + ((-x i : ℝ) : ℂ) by push_cast; ring]
  ring
end

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

end GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum

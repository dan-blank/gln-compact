import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Steps
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.CuspFormComparison

open NumberField RamanujanSelberg Complex
open scoped Pointwise

namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
open Grand.Edge (power)
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem power_eq_exp_logNormDet (s : ℂ) (g : G k n) : power s g = exp (s * lnd g) := by
  have : RamanujanBound.Change.detPos g = -lnd g := by rw [RamanujanBound.Change.detPos, GaussianFoundations.Ideles.pos_mk, GaussianFoundations.Ideles.inorm_eq]; rfl
  simp [power, this]

theorem power_unit (s : ℂ) (g : G k n) {v : Pl k} {x : AdicGeneralLinear v n} (hx : ‖x.val.det‖ = 1) : power s (g * finitePlaceEmbedding v x) = power s g := by
  rw [Grand.Jacquet.power_mul, power_eq_exp_logNormDet s (finitePlaceEmbedding v x), Proofs₂.BandIdentityComparison.logDet_localEmbed_eq_log_norm_det adelicAnalysis_aux_three_holds adelic_analysis_logarithm_statement, hx]; simp

end GeneralLinearForms.JacquetLanglandsSteinberg

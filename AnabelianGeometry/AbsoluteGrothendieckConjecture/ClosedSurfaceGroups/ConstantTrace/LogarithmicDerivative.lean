import AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.WeightZeroVectors
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.TorsionPointVanishing

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dth_trace {h R : ℕ} (φ : padicRationalSpace p h →+ ℂ_[p]) (M : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) :
    auxiliaryDerivationDatum p φ M.trace = (M.map (auxiliaryDerivationDatum p φ)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, dth_map_sum, Matrix.map_apply]

theorem dth_map_inv {h R : ℕ} (φ : padicRationalSpace p h →+ ℂ_[p]) {U V : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)} (hUV : U * V = 1) :
    V.map (auxiliaryDerivationDatum p φ) = -(V * U.map (auxiliaryDerivationDatum p φ) * V) := by
  have h1 : (1 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)).map (auxiliaryDerivationDatum p φ) = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.one_apply]
    split_ifs
    · simpa using dth_C_eq_zero φ 1
    · simpa using dth_C_eq_zero φ 0
  have h2 := matrix_map_dth_mul φ V U
  rw [mul_eq_one_comm.1 hUV, h1] at h2
  have h3 := congrArg (· * V) h2
  simp only [add_mul, Matrix.mul_assoc _ U V, hUV, mul_one, zero_mul] at h3
  exact eq_neg_of_add_eq_zero_right h3.symm

theorem dth_trace_logDeriv_comm {h R : ℕ} (φ ψ : padicRationalSpace p h →+ ℂ_[p]) {U V : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)} (hUV : U * V = 1) :
    auxiliaryDerivationDatum p ψ (V * U.map (auxiliaryDerivationDatum p φ)).trace = auxiliaryDerivationDatum p φ (V * U.map (auxiliaryDerivationDatum p ψ)).trace := by
  rw [dth_trace, dth_trace, matrix_map_dth_mul, matrix_map_dth_mul, matrix_map_dth_comm φ ψ U, dth_map_inv _ hUV, dth_map_inv _ hUV, Matrix.trace_add,
    Matrix.trace_add, neg_mul, neg_mul, Matrix.trace_neg, Matrix.trace_neg, Matrix.mul_assoc _ V,
    Matrix.mul_assoc _ V, Matrix.trace_mul_comm (V * U.map (auxiliaryDerivationDatum p ψ))]

variable {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
  {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}

theorem tr_ev_t (hS : TorsionTranslationRingHom p) (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u)
    {ζ : Fin (d + 1 + e) → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (j : Fin (d + 1)) : t j ∈ polydiscFunctionSubring p _ ∧ evZ p ζ (t j) = 0 := by
  rw [th_eq_logCoordinate_castAdd₂ hHT hL, invMatrixLogCoordinate]
  have := fun i => mul_mem (C_mem_polydiscFunctionSubring (linearFormMatrixInv c up (Fin.castAdd e j) i)) (show _ ∈ polydiscFunctionSubring p _ from (hS _).2.2.1 i)
  refine ⟨sum_mem fun i _ => this i, ?_⟩
  rw [evZ_sum hS hζ _ this]
  exact Finset.sum_eq_zero fun i _ => by
    rw [evZ_mul hS hζ (C_mem_polydiscFunctionSubring _) ((hS _).2.2.1 i), evZ_log hS hζ, mul_zero]

theorem tr_s_tr {R : ℕ} (s : padicComplexPowerSeries p (d + 1 + e) →+* padicComplexPowerSeries p (d + 1 + e))
    {U V T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} (hUV : U * V = 1)
    (hU : U * T.map s = U.map (senDerivation₂ p d e c t) + T * U) :
    s T.trace = T.trace + ∑ j, t j * (V * U.map (auxiliaryDerivationDatum p (c j))).trace := by
  have hVU : V * U = 1 := mul_eq_one_comm.1 hUV
  have h1 : T.map s = V * (U.map (senDerivation₂ p d e c t) + T * U) := by rw [← hU, ← Matrix.mul_assoc, hVU, one_mul]
  have h2 : s T.trace = (T.map s).trace := by simp only [Matrix.trace, Matrix.diag_apply, map_sum, Matrix.map_apply]
  rw [h2, h1, mul_add, Matrix.trace_add, Matrix.trace_mul_comm V (T * U), Matrix.mul_assoc, hUV, mul_one, add_comm _ T.trace,
    matrix_map_E_eq_sum_smul_map_dth, Finset.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.Tr

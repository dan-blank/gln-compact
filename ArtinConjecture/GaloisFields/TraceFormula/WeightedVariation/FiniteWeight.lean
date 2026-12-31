import ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.ZeroMeasure
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_l4n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L4

theorem single_le_sum_range {R r : ℕ} (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hr : r ≤ R) :
    f r ≤ ∑ i ∈ Finset.range (R + 1), f i :=
  Finset.single_le_sum (fun i _ => hf i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))

theorem alg_gamma (f F u U z α Xv m p1 p2 O : ℝ) (hf0 : 0 ≤ f) (hf : f ≤ F) (hu0 : 0 ≤ u) (hu : u ≤ U)
    (hX : 1 ≤ Xv) (hm : 1 ≤ m) (hp1 : p1 ≤ O) (hp2 : p2 ≤ O) (hz0 : 0 ≤ z) (hz : z ≤ α) :
    f * u * Xv ^ p1 * m ^ p2 * z ≤ F * U * Xv ^ O * m ^ O * α := by
  have a1 : Xv ^ p1 ≤ Xv ^ O := Real.rpow_le_rpow_of_exponent_le hX hp1
  have a2 : m ^ p2 ≤ m ^ O := Real.rpow_le_rpow_of_exponent_le hm hp2
  have q1 : 0 ≤ Xv ^ p1 := Real.rpow_nonneg (by linarith) _
  have q2 : 0 ≤ m ^ p2 := Real.rpow_nonneg (by linarith) _
  have q3 : 0 ≤ Xv ^ O := Real.rpow_nonneg (by linarith) _
  have q4 : 0 ≤ m ^ O := Real.rpow_nonneg (by linarith) _
  have h1 : f * u ≤ F * U := mul_le_mul hf hu hu0 (hf0.trans hf)
  have h2 : f * u * Xv ^ p1 ≤ F * U * Xv ^ O := mul_le_mul h1 a1 q1 (mul_nonneg (hf0.trans hf) (hu0.trans hu))
  have h3 : f * u * Xv ^ p1 * m ^ p2 ≤ F * U * Xv ^ O * m ^ O :=
    mul_le_mul h2 a2 q2 (mul_nonneg (mul_nonneg (hf0.trans hf) (hu0.trans hu)) q3)
  exact mul_le_mul h3 hz hz0 (mul_nonneg (mul_nonneg (mul_nonneg (hf0.trans hf) (hu0.trans hu)) q3) q4)

end ArtinGaloisProofs.a12_l4n

import ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.Reduction
import ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.DyadicSum
import ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.SumInequality
import ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.SingleSlice
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_l4n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L4

theorem slice_alg (KP Tc Xo Q OP OPp Cy M E a : ℝ) (hTc : 0 ≤ Tc) (hXo : 0 ≤ Xo) (hE : 0 ≤ E) (hQ : 0 < Q)
    (hCyQ : 1 ≤ Cy * Q) (hCy : 1 ≤ Cy) (hOP : OP ≤ OPp) (hOPp : 0 ≤ OPp) (ha : a = M / 2 - OPp) :
    KP * Tc * Xo * max 1 Q ^ OP * Q ^ (-(M / 2)) * E ≤ max KP 0 * Tc * Xo * Cy ^ OPp * E * Q ^ (-a) := by
  have h1 : max 1 Q ^ OP ≤ max 1 Q ^ OPp := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hOP
  have hmax : max 1 Q ≤ Cy * Q := max_le hCyQ (by nlinarith)
  have h2 : max 1 Q ^ OPp ≤ (Cy * Q) ^ OPp := Real.rpow_le_rpow (by linarith [le_max_left 1 Q]) hmax hOPp
  rw [Real.mul_rpow (by linarith) hQ.le] at h2
  have h3 : Q ^ OPp * Q ^ (-(M / 2)) = Q ^ (-a) := by rw [← Real.rpow_add hQ, ha]; ring_nf
  have p1 : 0 ≤ max 1 Q ^ OP := Real.rpow_nonneg (by linarith [le_max_left 1 Q]) _
  have p2 : 0 ≤ Q ^ (-(M / 2)) := Real.rpow_nonneg hQ.le _
  have p3 : 0 ≤ Cy ^ OPp := Real.rpow_nonneg (by linarith) _
  have p4 : 0 ≤ Q ^ OPp := Real.rpow_nonneg hQ.le _
  calc KP * Tc * Xo * max 1 Q ^ OP * Q ^ (-(M / 2)) * E
      ≤ max KP 0 * Tc * Xo * max 1 Q ^ OP * Q ^ (-(M / 2)) * E := by
        gcongr; exact le_max_left _ _
    _ ≤ max KP 0 * Tc * Xo * (Cy ^ OPp * Q ^ OPp) * Q ^ (-(M / 2)) * E := by
        gcongr; exact h1.trans h2
    _ = max KP 0 * Tc * Xo * Cy ^ OPp * E * (Q ^ OPp * Q ^ (-(M / 2))) := by ring
    _ = _ := by rw [h3]

theorem len_zero_eq {B : ArtinGalois.AW.Places} : ((ArtinGalois.AW.Places.len (0 : B.P →₀ ℕ) : ℕ) : ℝ) = 1 := by
  simp [ArtinGalois.AW.Places.len]

end ArtinGaloisProofs.a12_l4n

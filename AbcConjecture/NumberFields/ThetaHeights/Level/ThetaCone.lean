module
public import AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel
public import AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.ExactReduction
public import AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Complements
public import AbcConjecture.NumberFields.ThetaHeights.ThetaCone.FibresAlmostAllPrimes
public import AbcConjecture.NumberFields.Preliminaries.Smooth.WeakFrameOfCramer
public import AbcConjecture.NumberFields.Preliminaries.Smooth.FramedBase
public import AbcConjecture.NumberFields.Preliminaries.Smooth.CramerDifferential
public import AbcConjecture.NumberFields.Preliminaries.Integral.LiftAlgebraicallyClosed
public import AbcConjecture.NumberFields.Preliminaries.Algebra.LiftPoints
public import AbcConjecture.NumberFields.Preliminaries.Analysis.PolynomialExtension
public import AbcConjecture.NumberFields.Preliminaries.Analysis.LocalInverse
public import AbcConjecture.NumberFields.Preliminaries.Analysis.ConnectedComplement
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Symmetry.SameType
public import AbcConjecture.NumberFields.Preliminaries.Analysis.RootBound
public import AbcConjecture.NumberFields.Preliminaries.Algebra.LinearNormalization
public import AbcConjecture.NumberFields.Preliminaries.Analysis.JacobianIndependent
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Vanishing.Main
public import AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.ThetaRealisation
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

theorem levelGood_of_le {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hle : thetaLevel g ≤ M) :
    LevelGood g (1 / siegelDenom g) M := by
  have hD : (0 : ℝ) < siegelDenom g := by exact_mod_cast siegelDenom_pos g
  have hL : 2 * levelAt g (siegelDenom g) ≤ M := (thetaLevel.eq_1 g).symm.trans_le hle
  refine ⟨one_div_pos.mpr hD, hM, h4, fun g' hg' => ?_, analyticGood_of_le (siegelDenom_pos g) (by omega),
    analyticGood_of_le (siegelDenom_pos g) (by omega)⟩
  refine (reducesTo_siegelDenom g' hM h4).anti (one_div_le_one_div_of_le ?_ ?_)
  · exact_mod_cast siegelDenom_pos g'
  · exact_mod_cast siegelDenom_mono hg'

end AbcNumberFields.ThetaHeights

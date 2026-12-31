import AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveResiduesStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.QuadraticExample.ResidueIdentity
import Mathlib.RingTheory.Derivation.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.MomentData
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.DerivationExtension

namespace AbsoluteGrothendieck.ResiduesAndForms.C.QuadraticExample

noncomputable section

open Polynomial

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K]

instance charZeroGaussCompletionTwo : CharZero (GaussCompletion K 2) :=
  charZero_of_injective_ringHom (gaussCompletionConst K 2).injective

end

end AbsoluteGrothendieck.ResiduesAndForms.C.QuadraticExample

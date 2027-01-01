import Mathlib
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Statements

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

def InfiniteOrderEqZeroImplication (q : ℕ) : Prop :=
  ValueZPowUniformizer.{u} q → InfiniteOrderEqZero.{u} q

def FrobeniusTermOrderGeImplication (q : ℕ) : Prop :=
  ValueZPowUniformizer.{u} q → FrobeniusTermOrderGe.{u} q

def FrobeniusCoeffUniqueImplication (q : ℕ) : Prop :=
  FrobeniusTermOrderGe.{u} q → InfiniteOrderEqZero.{u} q → FrobeniusCoeffUnique.{u} q

def FormsSpannedByDUniformizerImplication (q : ℕ) : Prop :=
  FrobeniusUniformizerPowersSpan.{u} q → FormsSpannedByDUniformizer.{u} q

def DUniformizerNeZeroImplication (q : ℕ) : Prop :=
  FrobeniusUniformizerPowersSpan.{u} q → FrobeniusCoeffUnique.{u} q → DUniformizerNeZero.{u} q

def DerivIntegralOfIntegralImplication (q : ℕ) : Prop :=
  FrobeniusUniformizerPowersSpan.{u} q → ValueZPowUniformizer.{u} q → FrobeniusTermOrderGe.{u} q → DerivIntegralOfIntegral.{u} q

end Z
end PadicSections

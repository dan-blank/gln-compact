import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Minors.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Contraction.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K MvPowerSeries Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def oneSubSenMatrix {h R : ℕ} (c : ℂ_[p]) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) :
    Matrix (Fin R) (Fin R) (MvPowerSeries (Fin h) ℂ_[p]) :=
  1 - senMatrixSeries p c Th

def seriesMatrixEval {h R : ℕ} (z : Fin h → ℂ_[p]) (F : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin h) ℂ_[p])) :
    Matrix (Fin R) (Fin R) ℂ_[p] :=
  Matrix.of fun i j => evalCpPowerSeries p z (F i j)

def seriesVectorEval {h R : ℕ} (z : Fin h → ℂ_[p]) (v : Fin R → MvPowerSeries (Fin h) ℂ_[p]) :
    Fin R → ℂ_[p] :=
  fun i => evalCpPowerSeries p z (v i)

def directionalDerivation {h : ℕ} (y : Fin h → ℂ_[p]) (f : MvPowerSeries (Fin h) ℂ_[p]) :
    MvPowerSeries (Fin h) ℂ_[p] :=
  ∑ i, y i • invariantDerivationPadicComplex p i f

def directionalDerivationMatrix {h R : ℕ} (y : Fin h → ℂ_[p]) (F : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin h) ℂ_[p])) :
    Matrix (Fin R) (Fin R) (MvPowerSeries (Fin h) ℂ_[p]) :=
  Matrix.of fun i j => directionalDerivation p y (F i j)

def directionalDerivationVector {h R : ℕ} (y : Fin h → ℂ_[p]) (v : Fin R → MvPowerSeries (Fin h) ℂ_[p]) :
    Fin R → MvPowerSeries (Fin h) ℂ_[p] :=
  fun i => directionalDerivation p y (v i)

def firstOrderMatrixCombination {h R : ℕ} (c : ℂ_[p]) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p])
    (y : Fin h → ℂ_[p]) : Matrix (Fin R) (Fin R) ℂ_[p] :=
  ∑ l, y l • senMatrixLinearCoeff p c Th l

def logOneAddXPadicComplex {h : ℕ} (i : Fin h) : MvPowerSeries (Fin h) ℂ_[p] :=
  fun M => if M = Finsupp.single i (M i) ∧ 0 < M i then
    (-1 : ℂ_[p]) ^ (M i + 1) / (M i : ℂ_[p]) else 0

def logDerivation {h : ℕ} (P : Matrix (Fin h) (Fin h) ℂ_[p]) (f : MvPowerSeries (Fin h) ℂ_[p]) :
    MvPowerSeries (Fin h) ℂ_[p] :=
  ∑ i, ∑ j, P i j • (logOneAddXPadicComplex p i * invariantDerivationPadicComplex p j f)

def seriesToPadicComplex {h : ℕ} (f : padicIntMvPowerSeries p h) : MvPowerSeries (Fin h) ℂ_[p] :=
  fun M => (rankOneBaseCp p).ι (coeff M f)

def oneSubSenMatrixAtZero : Prop :=
  ∀ (h R : ℕ) (c : ℂ_[p]) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p])
    (y : Fin h → ℂ_[p]),
    seriesMatrixEval p 0 (oneSubSenMatrix p c Th) = 1 - senMatrixConstTerm p Th ∧
      seriesMatrixEval p 0 (directionalDerivationMatrix p y (oneSubSenMatrix p c Th)) = -firstOrderMatrixCombination p c Th y

def minorsTateGaussBound : Prop :=
  ∀ (hp2 : p ≠ 2) (h R m k : ℕ) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]),
    isNullColMatrix Th → ∀ I J : Finset (Fin R),
      sortedMinor m (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) I J ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) ∧
        polyradiusGaussNorm (fun _ => torsionPointRadius p k) (sortedMinor m (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th) I J) ≤
          (max 1 (matrixSupNorm Th)) ^ m

def evalCommutesWithMinors : Prop :=
  ∀ (h R m k : ℕ) (F : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin h) ℂ_[p])),
    (∀ i j, F i j ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) →
    ∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z → ∀ (y : Fin h → ℂ_[p]) (I J : Finset (Fin R)),
      evalCpPowerSeries p z (sortedMinor m F I J) = sortedMinor m (seriesMatrixEval p z F) I J ∧
        evalCpPowerSeries p z (directionalDerivation p y (sortedMinor m F I J)) =
          minorEpsCoeff m (seriesMatrixEval p z F) (seriesMatrixEval p z (directionalDerivationMatrix p y F)) I J

def logDerivationVanishesAtTorsion : Prop :=
  ∀ (h k : ℕ) (P : Matrix (Fin h) (Fin h) ℂ_[p]) (y : Fin h → ℂ_[p])
    (f : MvPowerSeries (Fin h) ℂ_[p]), f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) →
    (∀ j, ∑ i, y i * P i j = 0) → ∀ z, isLevelTorsionPoint p k z →
      evalCpPowerSeries p z (logDerivation p P f) = 0 ∧ evalCpPowerSeries p z (directionalDerivation p y (logDerivation p P f)) = 0

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core

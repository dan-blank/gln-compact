module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.RelativeLengths.OnePrime
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.ChainSums.Chain
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.FiltrationInterval.OneIndex
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Frame
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.ExactSystems
public import AbcConjecture.Foundations.Heights.Transfer.FiberBounds
import AbcConjecture.Foundations.Heights.NodeIncrement.Limit
public import AbcConjecture.Foundations.Heights.Transfer.CharacteristicTwoBound
import AbcConjecture.Foundations.Heights.CarryModel.FanoInequality
public import AbcConjecture.Foundations.Heights.LimitSpace.FlatCones
public import AbcConjecture.Foundations.Heights.LimitSpace.Defs
public import AbcConjecture.Foundations.Heights.Transfer.LimitCone02
public import AbcConjecture.Foundations.Heights.Transfer.TilingLaws
public import AbcConjecture.Foundations.Heights.Variables.MostPrimes
public import AbcConjecture.Foundations.Heights.ShearDivision.Residues
public import AbcConjecture.Foundations.Heights.PairSizes.BlockResidues
public import AbcConjecture.Foundations.Heights.LimitSpace.CongruentVariables
public import AbcConjecture.Foundations.Statement.RingIdentity
public import AbcConjecture.Foundations.JetTheory.RankTwo
public import AbcConjecture.Foundations.JetTheory.TripodFiberFormula
public import AbcConjecture.Foundations.JetTheory.Bands
public import AbcConjecture.Foundations.JetTheory.Jets
public import AbcConjecture.Foundations.JetTheory.Lifts.WindowTowers
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling
public import AbcConjecture.Foundations.JetTheory.Lifts.Induction.Periodicity
public import AbcConjecture.Foundations.JetTheory.AlgebraicClosureModels

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.WittJets
open Heights Heights.Setup ValLat

variable {R : Regime}

structure Data (X : ExactnessPredicate) (R : Regime) (τ : Fin 7 → ℝ≥0) where
  S : Plus X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : BlockName₂ R.n → IntVariableSeq
  conf : R.Config Z (siz R τ)
  E : ∀ p : ℕ × Nat.Primes, BlockName₂ R.n → NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.Hat Z E

namespace Data
variable {X : ExactnessPredicate} {τ : Fin 7 → ℝ≥0} (d : Data X R τ)

abbrev T : Setup R := d.S.toSetup
variable {y z : Pt IntegerSeq} {u : ℕ → ℕ} {g : ℝ}

end Data

end AbcFoundations.WittJets

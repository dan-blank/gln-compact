module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Locality
public import AbcConjecture.Foundations.Heights.LimitSpace.CongruentVariables
public import AbcConjecture.Foundations.Heights.Variables.MostPrimes
public import AbcConjecture.Foundations.Heights.ShearDivision.Residues
import AbcConjecture.Foundations.Statement.RingIdentity
public import AbcConjecture.Foundations.WittJets.Definitions.LimitStructures
public import AbcConjecture.Foundations.Statement.RingIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

noncomputable section

namespace AbcFoundations.WittJets
open Heights

def siz (R : Regime) (τ : Fin 7 → ℝ≥0) : BlockName₂ R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.l * R.J i
  | (_, true) => R.LogScaleSq

variable {R : Regime} {τ : Fin 7 → ℝ≥0} {Z : BlockName₂ R.n → IntVariableSeq} {y : Pt IntegerSeq}

variable {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c)

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.Config Z (siz R τ)) (hy : Adm R τ y)
include hn hτ h

end AbcFoundations.WittJets

module

public import AbcConjecture.Foundations.Statement.RingIdentity
public import AbcConjecture.Foundations.WittJets.Definitions.LimitStructures
import AbcConjecture.Foundations.WittJets.LiouvillePoints.BlockFrames.Basic

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

noncomputable section

namespace AbcFoundations.WittJets
open Heights BlockFrames

def siz (R : Regime) (τ : Fin 7 → ℝ≥0) : BlockName₂ R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.l * R.J i
  | (_, true) => R.LogScaleSq

variable {R : Regime} {τ : Fin 7 → ℝ≥0} {Z : BlockName₂ R.n → IntVariableSeq} {y : Pt IntegerSeq}

variable {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c)

def pnt (Z : BlockName₂ R.n → IntVariableSeq) (y : Pt IntegerSeq) (s t : Blk R.n → ℝ≥0) : W.X := W.K (fr y Z) (wt s t)

def ww (τ : Fin 7 → ℝ≥0) (Z : BlockName₂ R.n → IntVariableSeq) (y : Pt IntegerSeq) : W.X := pnt W Z y (fun β => τ β.l) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.Config Z (siz R τ)) (hy : Adm R τ y)
include hn hτ h

end AbcFoundations.WittJets

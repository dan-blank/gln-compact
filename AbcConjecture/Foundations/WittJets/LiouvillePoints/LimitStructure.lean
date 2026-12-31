module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.RelativeLengths.OnePrime
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.ChainSums.Chain
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.FiltrationInterval.OneIndex
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Frame
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.ExactSystems
public import AbcConjecture.Foundations.Heights.Transfer.LimitStructure

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.WittJets
open Heights Heights.Setup ValLat

variable {R : Regime}

def limitHeightInequalitiesOfSetup (S : Setup R) (hn : 0 < R.n) : LimitHeightInequalities R (fun _ => 1) (fun _ => 1) fun _ => 2 :=
  S.world hn (fun _ => ⟨one_pos, le_rfl, rfl, Nat.coprime_one_left 1⟩) (Regime.exp_const _)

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

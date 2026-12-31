import AbcConjecture.NumberFields.LiouvilleRule.Statements
import AbcConjecture.NumberFields.LiouvilleRule.Frame
import AbcConjecture.Foundations.WittJets.LiouvillePoints.LimitStructure

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.G
open AbcFoundations AbcFoundations.Heights
open AbcFoundations.WittJets (LatticeWord ExactnessPredicate Scale Plus limitHeightInequalitiesOfSetup)

namespace LimitFrameConstruction
open AbcFoundations.WittJets hiding Adm Atom Blk BlockName₂ fr wt res LimitConfiguration Data pnt ww siz atP nb NameWeight Pt LiouvilleLimitExists RelLengthDimensionComparison
open Heights.Setup ValLat

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

variable {R : Regime} {a b c : ℕ → ℕ}

structure FramedConfig (R : Regime) (τ : ι → ℝ≥0) (W : LimitHeightInequalities R a b c) (Z : BlockVariableName dep → IntVariableSeq) : Prop where
  conf : R.Config Z (frameSizes dep R τ)
  config_fr : ∀ y, Admissible R τ y → R.Config (fr dep y Z) (frameSizes dep R τ)
  hat_fr : ∀ y E, R.Hat Z E → R.Hat (fr dep y Z) fun p => fr dep (residues p.1 ((p.2 : ℕ) ^ R.n) y) (E p)
  framePointAdd : ∀ y, Admissible R τ y → ∀ s s' t t',
    framePoint dep W Z y (s + s') (t + t') = framePoint dep W Z y s t ⊞ framePoint dep W Z y s' t'
  framePointSmul : ∀ y, Admissible R τ y → ∀ (ξ : ℝ≥0) s t, framePoint dep W Z y (ξ • s) (ξ • t) = ξ • framePoint dep W Z y s t
  framePoint_eq_zero : ∀ y, Admissible R τ y → ∀ s t, framePoint dep W Z y s t = 0 ↔ s = 0 ∧ t = 0
  framePointInvariant : ∀ y, Admissible R τ y → ∀ s t, (∀ β, s β ≤ t β ∨ y (Blk.l β) = 0) → framePoint dep W Z y s t = framePoint dep W Z 0 s t
  DFramePoint : ∀ y, Admissible R τ y → ∀ s t, W.D (framePoint dep W Z y s t) = ip (framePoint dep W Z y s t) (weightPoint dep W τ Z y)
  innerFramePointEqZero : ∀ y, Admissible R τ y → ∀ s t, ip (framePoint dep W Z y s 0) (framePoint dep W Z y 0 t) = 0
  top_weightPoint : ∀ y, Admissible R τ y → ∀ 𝔭 : LimitPlaceIndex, 𝔭.IsAdmissiblePlace R → 𝔭.depth R = 1 → W.toLimData.Top 𝔭 (weightPoint dep W τ Z y)
  rayFramePoint : ∀ y, Admissible R τ y → ∀ 𝔭 : LimitPlaceIndex, 𝔭.IsAdmissiblePlace R → 0 < 𝔭.depth R → ∀ s s' t t',
    W.toLimData.Ray 𝔭 (framePoint dep W Z y s t) (framePoint dep W Z y s' t')
  nuFramePointOfDepthOne : ∀ y, Admissible R τ y → ∀ (u : ℕ → ℕ) (l : ι), dep l = 1 → (LimitPlaceIndex.fin u).IsAdmissiblePlace R → 0 < (LimitPlaceIndex.fin u).depth R →
    2 * (LimitPlaceIndex.fin u).depth R < τ l → y l = cst u → ∀ s : Blk dep → ℝ≥0, (∀ β, s β = if Blk.l β = l then 1 else 0) →
    W.ν (.fin u) (framePoint dep W Z y s 0) = W.ν (.fin u) (framePoint dep W Z 0 s 0)
  ν_small : W.toLimData.Scale → ∀ u : ℕ → ℕ, (LimitPlaceIndex.inf u).IsAdmissiblePlace R → (LimitPlaceIndex.inf u).depth R = 1 → ∀ y, RateZero R y →
    W.ν (.inf u) (weightPoint dep W τ Z y) = W.ν (.inf u) (weightPoint dep W τ Z 0)
end Frames

section World
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) {R : Regime}

structure Data (X : ExactnessPredicate) (R : Regime) (τ : ι → ℝ≥0) where
  S : Plus X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : BlockVariableName dep → IntVariableSeq
  frm : FramedConfig dep R τ (limitHeightInequalitiesOfSetup S.toSetup hn) Z
  E : ∀ p : ℕ × Nat.Primes, BlockVariableName dep → JetTheory.NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.Hat Z E

namespace Data
variable {dep} {X : ExactnessPredicate} {τ : ι → ℝ≥0} (d : Data dep X R τ)

abbrev T : Setup R := d.S.toSetup
variable {y z : ι → IntegerSeq} {u : ℕ → ℕ} {g : ℝ}

end Data
end World

end LimitFrameConstruction

end AbcNumberFields.G

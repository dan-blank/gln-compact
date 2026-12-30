import AbcConjecture.NumberFields.AllDegrees.SingleScale.RepresentativeStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app shA Sep)
open AbcNumberFields.E.Scale (wtN AdmissibleWeights)
open AbcNumberFields.G (Blk BlockVariableName)

section
variable {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
structure RungLaws : Prop where
  singleScaleRungBounds : ∀ l, 1 ≤ rr K τ l ∧ rr K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rr K τ l ∧ rr K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  rung_injective : ∀ β β' i i', i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 → rung K dep β i = rung K dep β' i' → β = β' ∧ i = i'
  chainVariable_ne : ∀ β β' i, rung K dep β i ≠ .inr (β', true)
  chainVariable_succ : ∀ x : UpperLevelIndex K dep, rung K dep x.1 ((x.2 : ℕ) + 1) = .inl x
  size_rung : ∀ β i, i ≤ K.Q ^ 13 + 1 → sz K dep (rung K dep β i) = K.zW + i * K.L
  profile_rung : ∀ β i j, i ≤ rr K τ (G.Blk.l β) → aP K dep τ (rung K dep β i, j) = wtN (G.Blk.j β) i j
  a0_top : ∀ β j, a0 K dep τ (base K dep τ (β, false), j) = wtN (G.Blk.j β) (rr K τ (G.Blk.l β)) j
  interlace : ∀ (β : Blk dep) i, Interlace (wtN (n := n) (G.Blk.j β) (i + 1)) (wtN (G.Blk.j β) i)
  kind : (∀ β i, Kind.int (rung K dep β i) = false) ∧ ∀ α, Kind.int (base K dep τ α) = Kind.int α
  base_inj : Function.Injective (base K dep τ)
  thI_base : ∀ ω, (∀ α j, thI K dep τ ω (base K dep τ α, j) = th K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (base K dep τ) → thI K dep τ ω x = 0
  card : Fintype.card (ScaleVariable K dep) ≤ K.Q ^ 15 ∧ Fintype.card (UpperLevelIndex K dep) ≤ K.Q ^ 15 ∧ Fintype.card (BlockVariableName dep) ≤ K.Q ^ 15
  size : ∀ x, K.Size (Kind.int x) (sz K dep x) ∧ K.zX ≤ sz K dep x
  sum : ∑ x, (aY K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (aP K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (th K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
end

def Shallow {A : Host} {n : ℕ} (K : Ctx A n) (q : Nat.Primes) (M : A.O) : Prop :=
  ∀ (u : A.O) (G : ℕ), u ∣ M → logNorm (u ^ G) = G * logNorm u ∧ G * (logNorm u - K.S.lP) ≤ depthOff q (u ^ G)
def GoodExists : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (cuts : List (ι → ℝ≥0)) (M : A.O), cuts.length ≤ K.Q → M ≠ 0 →
  logNorm M ≤ K.Q * K.J → ∃ (q : Nat.Primes) (m : ℕ), Good R q m ∧ Shallow K q M ∧ ∀ ω ∈ cuts, R.Clean q ω
def LadderMove : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (q : Nat.Primes) (Z : ScaleVariable K dep × K.C → IVar) (pt : A.X q) (u : ℤ) (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : Blk dep) (i : ℕ), i + 1 ≤ rr K τ (G.Blk.l β) →
    IsCarriedByMoveAtScale Z pt (each (addTo (rung K dep β (i + 1)) (rung K dep β i) u)) p δ) →
  IsCarriedByMoveAtScale Z pt (each (blockChainPartialSum K dep τ u)) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
def LatticeFacts : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → R.Ladder q m ∧
  (∀ g : GG, Off (mvF g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π →
    dist (g • R.pt q m) (R.pt q m) ≤ m * (3 * K.er 60)) ∧
  LipLaw K q (R.pt q m)
def AnchorFree : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ) (g : GG),
  Off (mvF g R.Z) (app (each (blockChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m))) R.Z) (K.π / 4) → K.S.Free R.I R.F g (10 * K.π) 1
def MergeBound : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → ∀ (T : A.M.F) (ε : ℝ), 0 ≤ ε →
  (∀ l < K.j₀, dist T (R.h l • T) ≤ ε) →
  Real.log (q : ℕ) * (A.pl q).b T (R.pt q m) ≤ K.er 11 * K.J * nrm T.ctr + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε
def AnchorSlope : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m →
  K.S.Slope R.I (fun y => -A.TwistedHeight q (R.pt q m) y) (fun l : Fin K.j₀ => R.h l) (K.er 11 * K.J)
    ((K.Q : ℝ) ^ 10 * K.lam * K.J) (K.er 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
def AnchorTop : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → TopLaw K q (R.pt q m) R.F
end AbcNumberFields.DegreeFree.Layer

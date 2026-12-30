import AbcConjecture.NumberFields.Effective.Scale.AuxiliaryPrimeLattice
import AbcConjecture.NumberFields.Effective.Scale.RepresentativeStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

section
variable {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
structure RungLaws : Prop where
  effectiveRungBounds : ∀ l, 1 ≤ rr K τ l ∧ rr K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rr K τ l ∧ rr K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  rung_injective : ∀ β β' i i', i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 → rung K dep β i = rung K dep β' i' → β = β' ∧ i = i'
  chainVariable_ne : ∀ β β' i, rung K dep β i ≠ .inr (β', true)
  chainVariable_succ : ∀ x : EffectiveUpperChainIndex K dep, rung K dep x.1 ((x.2 : ℕ) + 1) = .inl x
  size_rung : ∀ β i, i ≤ K.Q ^ 13 + 1 → sz K dep (rung K dep β i) = K.zW + i * K.L
  profile_rung : ∀ β i j, i ≤ rr K τ (G.Blk.l β) → aP K dep τ (rung K dep β i, j) = wtN (G.Blk.j β) i j
  a0_top : ∀ β j, a0 K dep τ (base K dep τ (β, false), j) = wtN (G.Blk.j β) (rr K τ (G.Blk.l β)) j
  interlace : ∀ (β : Blk dep) i, Interlace (wtN (n := n) (G.Blk.j β) (i + 1)) (wtN (G.Blk.j β) i)
  base_inj : Function.Injective (base K dep τ)
  thI_base : ∀ ω, (∀ α j, thI K dep τ ω (base K dep τ α, j) = th K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (base K dep τ) → thI K dep τ ω x = 0
  card : Fintype.card (EffectiveVariableIndex K dep) ≤ K.Q ^ 15 ∧ Fintype.card (EffectiveUpperChainIndex K dep) ≤ K.Q ^ 15 ∧ Fintype.card (BlockVariableName dep) ≤ K.Q ^ 15
  size : ∀ x, sz K dep x ∈ K.S.sizes ∧ K.zX ≤ sz K dep x
  sum : ∑ x, (aY K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (aP K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (th K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
end

def RungCombinatorics : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → RungLaws K dep τ
def ExistsBoxesWithCanonicalReps : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → Shape K dep τ → Nonempty (Ref K dep τ)
def GoodExists : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → Shape K dep τ → ∀ (R : Ref K dep τ) (cuts : List (ι → ℝ≥0)) (M : ℤ), cuts.length ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ (q : Nat.Primes) (m : ℕ), Good R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧ ∀ ω ∈ cuts, R.Clean q ω
def LatticeFacts : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → R.Ladder q m ∧
  (∀ g : GG, Off (mvF g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π → dist (g • R.pt q m) (R.pt q m) ≤ m * (3 * K.er 60)) ∧
  LipLaw K q (R.pt q m)
def AnchorTop : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → TopLaw K q (R.pt q m) R.F
def AnchorGain : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → GainLaw K q (R.pt q m) R.F (sz K dep ∘ base K dep τ)
def AnchorSmall : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → SmallLaw K q (fun l => m * rr K τ l) (R.pt q m) R.F
def AnchorRay : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) → R.Clean q ω →
  OnAuxiliaryCutRay K q (R.pt q m) R.F ω (R.auxiliaryPrimeLattice q m ω)
def AnchorShear : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → ∀ (ω : ι → ℝ≥0) (z : ι → ℤ) (g : GG), (∀ l, ω l ≠ τ l → z l = 0) →
  Off (mvF g R.Z) (app (shT K dep τ z) R.Z) K.π → Real.log (q : ℕ) * dist (g • R.auxiliaryPrimeLattice q m ω) (R.auxiliaryPrimeLattice q m ω) ≤ K.er 10 * K.J
def AnchorMoves : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → (∀ l, τ l * K.J ≤ (m * rr K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * rr K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → ℤ) → GG, mv 0 = 1 ∧
  ∀ z, AdmissibleNumerators₂ K q (fun l => m * rr K τ l) z →
    Off (mvF (mv z) R.Z) (app (shT K dep τ z) R.Z) K.π ∧ Off (mvF (mv z) R.F) (G.fr dep z R.F) K.π
def AnchorExists : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → Shape K dep τ → ∀ (cuts : List (ι → ℝ≥0)) (M : ℤ), cuts.length ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) →
  ∃ a : Anchor K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧ ∀ ω ∈ cuts, (∀ l, ω l = τ l ∨ ω l = 0) → a.HasNearlyFixedCutPoint ω

end AbcNumberFields.E.Scale

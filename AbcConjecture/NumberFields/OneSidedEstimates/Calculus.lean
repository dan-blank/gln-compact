import AbcConjecture.NumberFields.SharpBound.Main
import AbcConjecture.NumberFields.Calculus.Defs
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthDefs

namespace AbcNumberFields.OneSided
def cornerDepth (b : ℕ) : ℕ := 2 * Nat.sqrt (Nat.log 2 (6 * b) + 1) + 3
def inverseCornerMassBound (c n E : ℕ) : ℕ := 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * cornerDepth (c * n) ^ 2) *
  (128 * n ^ 3 * cornerDepth (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n)
def machineBound (L : ℕ → ℕ → ℕ) (c n E k : ℕ) : ℕ := L n ((k + 1) * inverseCornerMassBound c n E ^ 2)
def gapInverse (s k : ℕ) : ℕ := (2 * k + 2) ^ (4 * s + 12)
def localBound (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a) n (gapInverse s k) (Sharp.templateSize a s n k) + 1) * Sharp.templateSize a s n k
def calcBound (L : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := Sharp.homogBound (localBound (machineBound L))
end AbcNumberFields.OneSided

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.OneSided
open AbcFoundations AbcFoundations.Heights E
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)
open AbcFoundations.WittJets.WittPolynomials (O PolynomialsDegreeLT weightedDegreeLT indGt towerIndicator auxiliaryPoint ev)
open AbcFoundations.JetTheory (Kb)

section Words
variable {ι V : Type}
def joinAt (w : V) (ws : List V) (T : Finset ι) (x : ℝ) : LatticeWord (Letter ι V) :=
  .sups (.atom (.t w T x)) (ws.map fun v => .atom (.t v T x))
def narrow (e : ℝ) : Letter ι V → Letter ι V
  | .t z T θ => .t z T ((1 - e) * θ - e)
  | .c ω γ => .c ω ((1 - e) * γ + e)
structure LengthLaws [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N e : ℝ) (k : ℕ)
    (y : V → ι → ℤ) (len : LatticeWord (Letter ι V) → LatticeWord (Letter ι V) → ℝ) : Prop where
  nonneg : ∀ x x', 0 ≤ len x x'
  triangle : ∀ x x' x'', len x x'' ≤ len x x' + len x' x''
  inf_le : ∀ x x' x'', len x (x' ⊓ x'') ≤ len x x' + len x x''
  upper : ∀ (z w : V) (ws : List V) (T T' : Finset ι) (a c : ℝ), T.Nonempty → T ⊆ T' →
    (∀ F ∈ weightedDegreeLT p dep (Kb p) 1 ((1 + 3 * e) * N),
      (∀ v ∈ w :: ws, F ∈ indGt dep (Kb p) (auxiliaryPoint p (Kb p) (y v)) (towerIndicator T) ((c - a - 2 * e) * N)) →
      ev (Kb p) dep (auxiliaryPoint p (Kb p) (y z)) F = 0) →
    len (.atom (.t z T' a)) (joinAt w ws T c) ≤ 1 / k
  lower : ∀ (z : V) (T : Finset ι) (a : ℝ) (K : LatticeWord (Letter ι V)) (F : O (Kb p) dep), T.Nonempty → 3 * e ≤ a →
    K.All (Letter.IsBoundedAdmissibleLetter k) → wordSize₂ K ≤ k → ev (Kb p) dep (auxiliaryPoint p (Kb p) (y z)) F ≠ 0 →
    (∀ G ∈ weightedDegreeLT p dep (Kb p) 1 (3 * e * N), ∃ h : F * G ∈ PolynomialsDegreeLT p dep (Kb p) N,
      (⟨F * G, h⟩ : PolynomialsDegreeLT p dep (Kb p) N) ∈ BlockC.WordSpace₂ p dep N y K) →
    1 ≤ len (.atom (.t z T a)) K
end Words

def AutomorphicFormDictionary (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n c E : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ c → 4 ≤ E → ∃ s : Scale, s.A ≤ F c n E ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F c n E * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (ζ : Comb W n) (σ : ℝ)
      (X : G.BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ) (k : ℕ), 0 < k →
      WittJets.Exact ζ (σ ^ 2) → JetTheory.Unif (fun ω α => X α ω) → ((k + 1) * F c n E ^ 2 : ℕ) ≤ σ → σ ^ 3 ≤ p →
      LengthLaws p dep ((1 - 1 / E) * (s.N * σ)) (1 / E) k y fun x x' => F c n E *
        ValLat.rel (G.evP s ζ X σ y (x.map (narrow (1 / E)))) (G.evP s ζ X σ y (x'.map (narrow (1 / E))))

end AbcNumberFields.OneSided
